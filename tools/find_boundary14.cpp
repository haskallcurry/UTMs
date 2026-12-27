// Bounded search for different left turns and queue returns. The fixed
// reader adapts the sweeps of grill_walkers.md (CC BY-SA 4.0).
// Keep 20 instructions fixed. Halt on either C0 or C1 and allow each
// other unknown slot any defined action. A failed trial rules out all
// completions of the current assignment. The proof for all
// compiled inputs is in UTMs/Binary14/Boundary.
// g++ -O3 -std=c++17 tools/find_boundary14.cpp -o /tmp/boundary14
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
enum State { A, B, C, D, F, I, J, L, M, U, V, W, X, Y };
const std::string states = "ABCDFIJLMUVWXY";
constexpr int unknown = -1, halt = 56, origin = 31; // All tests use at most 30 moves.
using Tape = std::uint64_t;
using Table = std::array<int, 28>;
constexpr Tape ones = (Tape(1) << origin) - 1;
enum Goal { left, read, stop };

Tape cells(const std::string &word) {
    Tape t = 0;
    int pos = origin;
    for (char b : word) {
        if (b == '1')
            t |= Tape(1) << pos;
        ++pos;
    }
    return t;
}

std::string show(int action) {
    if (action == halt)
        return "---";
    return {char('0' + (action & 1)), action & 2 ? 'R' : 'L', states[action / 4]};
}

struct Trial {
    int state, start, limit;
    Tape initial, goal;
    Goal type;
};

struct Solver {
    Table table{};
    std::vector<Trial> tests;
    std::uint64_t branches = 0;
    int hits = 0;
    bool incomplete = false;

    // The local tape starts at origin. Everything to the left is one
    // except where a test deliberately puts a zero near a guard.
    void queue(int q, const std::string &input, const std::string &output, int limit) {
        tests.push_back({q, origin, limit, ones | cells(input), ones | cells(output), left});
    }
    Solver() {
        std::string rows[] = {"0RB1RA", "0RJ1RA", "??????", "1RF1RD", "??????", "0RJ1RI", "???1RI",
                              "0LM1LL", "???1LL", "0RA1RV", "0RU1RW", "0RD1RX", "1RW0RU", "??????"};
        for (int i = 0; i < 28; i++) {
            auto a = rows[i / 2].substr(3 * (i % 2), 3);
            table[i] = a[0] == '?'
                           ? unknown
                           : 4 * int(states.find(a[2])) + 2 * int(a[1] == 'R') + int(a[0] == '1');
        }
        // On the return over a one, clear it and move left over its guard.
        queue(F, "101", "001", 4);
        queue(F, "11", "01", 4);
        // F reading zero with a right neighbor of one.
        queue(F, "01", "01", 8);
        queue(F, "011", "011", 8);
        // Empty pop, left turn, double-zero crossing, and the two suffix scanners.
        tests.push_back({D, origin, 4, ones, 0, stop});
        for (auto s : {"100", "110"})
            tests.push_back({L, origin - 1, 11, cells(s), cells(s), read});
        for (auto s : {"001", "00111"}) {
            auto t = (ones ^ (Tape(1) << (origin - 2))) | cells(s);
            tests.push_back({L, origin + 1, 9, t, t, left});
        }
        queue(I, "", "1", 8);
        queue(A, "", "01", 10);
        // All nonempty valid data words through seven cells.
        for (int n = 1; n < 128; ++n) {
            std::string w;
            for (int z = n; z; z /= 2)
                w += char('0' + z % 2);
            if (w.find("00") != std::string::npos)
                continue;
            queue(D, "0" + w, "10" + w.substr(1), 9);
            queue(A, "0" + w, "0" + w + (w[0] == '0' ? "1" : "01"), 2 * int(w.size()) + 16);
        }
    }

    // Stop each bounded execution at the next unknown entry and try
    // all 56 write-move-destination actions there. The halt is preset.
    void visit(std::size_t test, int q, int p, Tape t, int budget) {
        for (;;) {
            const auto &r = tests[test];
            for (;;) {
                if (r.type == left && q == L && p <= origin - 1 && t == r.goal)
                    break;
                // The new prefix must be exactly 10 or 1010.
                if (r.type == read && q == U && p == origin &&
                    (t == (r.goal | (Tape(1) << (origin - 2))) ||
                     t == (r.goal | (Tape(5) << (origin - 4)))))
                    break;
                int key = 2 * q + int((t >> p) & 1);
                int action = table[key];
                if (action == halt) {
                    if (r.type != stop)
                        return;
                    break;
                }
                if (!budget || (r.type == left && p - (origin - 1) > budget))
                    return;
                if (action == unknown) {
                    ++branches;
                    for (int a = 0; a < halt; ++a) {
                        table[key] = a;
                        visit(test, q, p, t, budget);
                    }
                    table[key] = unknown;
                    return;
                }
                t = (t & ~(Tape(1) << p)) | (Tape(action & 1) << p);
                p += (action & 2) - 1;
                q = action / 4;
                --budget;
            }
            if (++test == tests.size())
                break;
            const auto &s = tests[test];
            q = s.state;
            p = s.start;
            t = s.initial;
            budget = s.limit;
        }
        for (int a : table)
            if (a == unknown) {
                incomplete = true;
                return;
            }
        ++hits;
        for (int i = 0; i < 14; ++i)
            std::cout << states[i] << '=' << show(table[2 * i]) << show(table[2 * i + 1])
                      << (i < 13 ? ' ' : '\n');
    }

    void run() {
        for (int key : {2 * C, 2 * C + 1}) {
            table[key] = halt;
            const auto &t = tests[0];
            visit(0, t.state, t.start, t.initial, t.limit);
            table[key] = unknown;
        }
        std::cerr << tests.size() << " tests, " << branches << " branch points, " << hits
                  << " tables\n";
    }
};
} // namespace

int main() {
    Solver s;
    s.run();
    if (s.incomplete) {
        std::cerr << "A surviving assignment has unused entries.\n";
        return 1;
    }
    return s.hits == 0;
}
