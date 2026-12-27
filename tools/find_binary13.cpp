// Bounded search for left turns and returns of a binary parity scanner.
// The reader adapts the sweeps in grill_walkers.md (CC BY-SA 4.0).
// Fix 18 instructions. Halt on either P0 or P1, and vary each of
// the seven remaining instructions over all 52 defined choices.
// g++ -O3 -std=c++17 tools/find_binary13.cpp -o /tmp/find13
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
enum State { A, B, D, F, I, J, L, M, P, U, V, W, X };
const std::string states = "ABDFIJLMPUVWX";
constexpr int unknown = -1, halt = 52, origin = 31; // Check bounds before each tape access.
using Tape = std::uint64_t;
using Table = std::array<int, 26>;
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
        std::string rows[] = {"0RB1RA", "0RI1RB", "1RJ1RD", "??????", "???1RA", "??????",
                              "0LM1LL", "???1LL", "??????", "0RA1RV", "0RU1RW", "0RD1RX", "1RW0RU"};
        for (int i = 0; i < 26; i++) {
            auto a = rows[i / 2].substr(3 * (i % 2), 3);
            table[i] = a[0] == '?'
                           ? unknown
                           : 4 * int(states.find(a[2])) + 2 * int(a[1] == 'R') + int(a[0] == '1');
        }
        queue(J, "101", "001", 4);
        queue(J, "11", "01", 4);
        queue(J, "01", "01", 8);
        queue(J, "011", "011", 8);
        tests.push_back({D, origin, 4, ones, 0, stop});
        for (auto s : {"100", "110"})
            tests.push_back({L, origin - 1, 11, cells(s), cells(s), read});
        // Only cross a doubled zero after two ones.
        for (auto s : {"001", "00111"}) {
            auto t = (ones ^ (Tape(1) << (origin - 3))) | cells(s);
            tests.push_back({L, origin + 1, 11, t, t, left});
        }
        queue(B, "", "101", 15);
        queue(A, "", "0101", 17);
        queue(A, "0", "0101", 17);
        // All nonempty valid data words through seven cells.
        for (int n = 1; n < 128; ++n) {
            std::string w;
            for (int z = n; z; z /= 2)
                w += char('0' + z % 2);
            if (w.find("00") != std::string::npos)
                continue;
            queue(D, "0" + w, "10" + w.substr(1), 9);
            bool odd = false;
            for (char b : w)
                odd ^= b == '0';
            queue(A, "0" + w, "0" + w + (odd ? "0101" : "101"), 2 * int(w.size()) + 20);
        }
    }

    // Stop each bounded execution at the next unknown entry and try
    // all 52 write-move-destination actions there. The halt is preset.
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
                if (p < 0 || p >= 64)
                    return;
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
        for (int i = 0; i < 13; ++i)
            std::cout << states[i] << '=' << show(table[2 * i]) << show(table[2 * i + 1])
                      << (i < 12 ? ' ' : '\n');
    }

    void run() {
        for (int key : {2 * P, 2 * P + 1}) {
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
