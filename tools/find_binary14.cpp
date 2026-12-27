// Reproduce a small part of the 14-state search. The baseline queue and
// prefix-XOR reader are adapted from grill_walkers.md (CC BY-SA 4.0).
//
// Delete G, redirect both incoming edges freely, choose a halt and allow
// up to three other changes. The editable entries are A0, B0, C0, D0,
// F1, I0 and J0. Keep the reader and the sweeps over ones fixed.
// On the first use of an unknown transition, branch over all its possible
// values. A failed trace prunes all completions of the current assignment.
//
// These are finite tests. See UTMs/Binary14 for the unbounded proof.
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace {
using Tape = std::uint64_t;
using Table = std::array<int, 28>;
constexpr int unknown = -1, halt = 56, origin = 16;
const std::string states = "ABCDFIJLMUVWXY";
const std::array<std::string, 14> baseline = {"0RB1RA", "0RC1RA", "1LJ1LL", "1RF1RD", "1RG0RI",
                                              "0RJ1RI", "1LL1RI", "0LM1LL", "1LY1LL", "0RA1RV",
                                              "0RU1RW", "0RD1RX", "1RW0RU", "0RU1RG"};

int parse(const std::string &s) {
    if (s[2] == 'G')
        return unknown;
    return 4 * int(states.find(s[2])) + 2 * int(s[1] == 'R') + int(s[0] == '1');
}

std::string show(int action) {
    if (action == halt)
        return "---";
    return {char('0' + (action & 1)), action & 2 ? 'R' : 'L', states[action / 4]};
}

Tape tape(const std::string &prog, int gap, const std::string &data) {
    std::string cells;
    for (char b : prog)
        cells += std::string{'1', b};
    int pos = origin - int(cells.size());
    cells += "0" + std::string(gap, '1') + "0" + data;
    Tape result = 0;
    for (char b : cells) {
        if (b == '1')
            result |= Tape(1) << pos;
        ++pos;
    }
    return result;
}

struct Test {
    Tape initial;
    Tape goal;
    int tail;  // position of the first cell after the data
    int front; // -2 for halt, -1 for pop, 0 or 1 for append
};

struct Search {
    Table ref{}, rules{};
    std::vector<Test> tests;
    std::map<std::pair<int, int>, std::vector<Table>> matches;
    std::uint64_t branches = 0;
    const int L = int(states.find('L'));

    void add(const std::string &prog, int gap, const std::string &data) {
        std::string updated = "0";
        for (char b : prog)
            updated += char('0' + (updated.back() != b));
        bool pop = updated.back() == '1';
        if (!pop && data.empty())
            return;
        auto initial = tape(prog, gap, data);
        auto goal = tape(updated, gap + int(pop), pop && !data.empty() ? data.substr(1) : data);
        int front = data.empty() ? -2 : pop ? -1 : data[0] - '0';
        tests.push_back({initial, goal, origin + gap + 2 + int(data.size()), front});
    }

    Search() {
        for (int i = 0; i < 28; ++i) {
            ref[i] = parse(baseline[i / 2].substr(3 * (i % 2), 3));
            bool edit = (i < 14 && i % 2 == 0) || i == 2 * int(states.find('F')) + 1;
            rules[i] = edit ? unknown : ref[i];
        }
        // Try the shortest distinguishing traces first.
        for (auto s : {"", "1", "01", "011", "101"})
            add("1", 2, s);
        for (auto s : {"1", "01", "101", "011", "0101"})
            add("0", 2, s);
        // All four-bit memories, two gap sizes, all valid data of length <= 6.
        for (int p = 0; p < 16; ++p) {
            std::string prog;
            for (int i = 0; i < 4; ++i)
                prog += char('0' + ((p >> i) & 1));
            for (int gap : {2, 5}) {
                add(prog, gap, "");
                for (int n = 1; n < 64; ++n) {
                    std::string data;
                    for (int u = n; u; u >>= 1)
                        data += char('0' + (u & 1));
                    if (data.find("00") == std::string::npos)
                        add(prog, gap, data);
                }
            }
        }
    }

    // The inferred append word is stored with its first bit least significant.
    // Accept any valid nonempty word of length at most three.
    static bool valid(int w) { return w == 1 || w == 2 || w == 3 || (5 <= w && w <= 7); }

    void visit(std::size_t test, Tape t, int p, int q, int steps, int edits, bool has_halt,
               std::array<int, 2> output) {
        while (test < tests.size()) {
            const auto &c = tests[test];
            for (;;) {
                if (p < 0 || p >= 64 || steps >= 96)
                    return;
                int key = 2 * q + int((t >> p) & 1);
                int action = rules[key];
                if (action == unknown) {
                    ++branches;
                    if (ref[key] != unknown) {
                        rules[key] = ref[key];
                        visit(test, t, p, q, steps, edits, has_halt, output);
                    }
                    if (!has_halt) {
                        rules[key] = halt;
                        visit(test, t, p, q, steps, edits, true, output);
                    }
                    int cost = int(ref[key] != unknown);
                    if (cost <= edits) {
                        for (int a = 0; a < halt; ++a) {
                            if (a == ref[key])
                                continue;
                            rules[key] = a;
                            visit(test, t, p, q, steps, edits - cost, has_halt, output);
                        }
                    }
                    rules[key] = unknown;
                    return;
                }
                if (action == halt) {
                    if (c.front != -2)
                        return;
                    break;
                }
                t = (t & ~(Tape(1) << p)) | (Tape(action & 1) << p);
                p += (action & 2) - 1;
                q = action / 4;
                ++steps;
                if (q != L || p != origin)
                    continue;
                if (c.front == -2)
                    return;
                if (c.front == -1) {
                    if (t != c.goal)
                        return;
                } else {
                    Tape diff = t ^ c.goal;
                    Tape w = diff >> c.tail;
                    if ((w << c.tail) != diff || w > 7 || !valid(int(w)))
                        return;
                    int &out = output[c.front];
                    if (out && out != int(w))
                        return;
                    out = int(w);
                }
                break;
            }
            if (++test == tests.size())
                break;
            t = tests[test].initial;
            p = origin;
            q = L;
            steps = 0;
        }
        // Count only fully determined tables.
        for (int action : rules)
            if (action == unknown)
                return;
        matches[{output[0], output[1]}].push_back(rules);
    }
};

std::string bits(int w) {
    std::string s;
    for (; w; w >>= 1)
        s += char('0' + (w & 1));
    return s;
}
} // namespace

int main(int argc, char **argv) {
    const bool all = argc > 1 && std::string(argv[1]) == "--all";
    Search search;
    search.visit(0, search.tests[0].initial, origin, search.L, 0, 3, false, {});
    std::cout << search.tests.size() << " tests, " << search.branches << " branch points\n";
    for (const auto &[words, tables] : search.matches) {
        std::cout << "On 0 append " << bits(words.first) << ", on 1 append " << bits(words.second)
                  << " (" << tables.size() << " tables)\n";
        for (const auto &row : tables) {
            for (int i = 0; i < 14; ++i)
                std::cout << states[i] << '=' << show(row[2 * i]) << show(row[2 * i + 1])
                          << (i < 13 ? ' ' : '\n');
            if (!all)
                break;
        }
    }
    return search.matches.empty();
}
