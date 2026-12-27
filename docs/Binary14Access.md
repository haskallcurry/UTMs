# Inspecting a compiled tape

The [Lean reader](../UTMs/Binary14/Access/Input.lean) computes the exact
length of the input and the bit at any address without constructing the
whole word. It uses the [numerical compiler](Binary14Output.md) shared
by all three fourteen-state tables.
To generate a full binary file, see the [compact compiler](Binary14Compact.md).

## Try it

From the repository root, after fetching the Mathlib cache, run

```sh
lake exe tape14 ---1RA 1 start:16 delimiter-8:12 header:16 end-8:12
```

The first invocation builds a native executable. This source has one
state. It halts on 0 and moves right over 1. Its initial tape contains
one 1. The target program alone has $2^{91}$ cells. Here are four
windows of the target input.

```text
start:16        1010101010101010
delimiter-8:12  101010110111
header:16       0101010101010101
end-8:12        111111100000
```

Changing the source rule on 1 to an immediate halt changes a particular
program cell from 1 to 0. The input data and the program length stay
the same. Use the same address for both queries.

```sh
lake exe tape14 ---1RA 1 2426174754117307372384266881
lake exe tape14 ------ 1 2426174754117307372384266881
```

For the [four-state source](../UTMs/Binary14/Result/Example.lean)
computing $2n+1$, enter 6 as `011`, least significant bit first.

```sh
lake exe tape14 0LB1LB_1LC1LC_0RD1RD_------ 011 marker-4:12 header:8
```

This prints the layout and the two windows. The theorem
`Result.Example.thirteen` establishes the answer 13. Expanding or
executing this entire target tape remains impractical.

For the [fixed universal words](Binary14Fixed.md), use `lake exe tape14 --fixed 6`
to inspect the six-copy tape or `lake exe tape14 --wrap 11` to encode
the fourteen-state input `11` with its output preserved. Both commands
accept the same windows as the general reader.

Replace the windows with `--run LIMIT` to [run a bounded simulation](Binary14Run.md)
and calculate the exact D0 count and gap length on a source halt.

## Input syntax

Use `lake exe tape14 TABLE TAPE [OFFSET[:COUNT] ...]`.

* **TABLE** gives the source machine. Each six-character row has the
  actions for 0 and 1 in order. Separate rows with `_`. An action is
  the bit to write, L or R and the next state, or `---` for a halt.
  The command line names up to 26 states A through Z and starts in A.
* **TAPE** is a binary word in left-to-right tape order. Place `@`
  just before the scanned bit, as in `11@001`. Without it the head
  scans the first bit. Use `@` alone for a blank tape.
* **OFFSET** is a signed decimal target address or a printed name with
  an optional signed displacement. **COUNT** defaults to one cell.
  Leave out all queries to print just the layout. Addresses use
  arbitrary-precision integers.

| Name | Target position |
|---|---|
| `start` | Initial head at cell 0 in L |
| `row` | First pair after the guaranteed initial run of `10` pairs |
| `delimiter` | Zero immediately after the program pairs |
| `marker` | Zero after the gap of ones |
| `data` | First cell of the queue |
| `header` | First 1 of the first packet's unary address, encoded as alternating `01` |
| `phase` | Start of the phase suffix, possibly empty |
| `end` | One past the explicit trailing blank |

Program cells can take much longer to calculate than queue cells.
Short windows work best. Run `lake exe tape14 --check` to compare the
counting algorithm with direct enumeration and check the examples.

## What Lean verifies

The [input theorem](../UTMs/Binary14/Access/Input.lean) holds for every
finite source machine, configuration and integer position.

```lean
theorem read (idx : Label Q → ℕ) (i : ℤ) :
    (prepare M c idx).cell i =
      if i < 0 then false else (Result.inputWord M c)[i.toNat]?.getD false
```

`Access.length` proves that the reported tape length agrees with the
compiler as well. The [command-line front end](../tools/Tape14.lean)
passes a fast label index to `prepare`. The reader checks the index
against the actual list of labels and falls back to the original
numbering if needed. The theorem holds for any candidate index.
The command parser and printed formatting are tested separately.

### The program

The [packing theorem](../UTMs/Binary14/Access/Packing.lean) gives an
alternative to recursively materializing the two halves of the program.
Number raw commands from 0, with A encoded by 0 and D by 1. Packed bit
$i$ is the XOR of all commands at indices $j$ containing every set bit
of $i$. At the physical level cell $2i$ is 1 and cell $2i+1$ holds
that packed bit.

Use rows of $H$ consecutive command positions. Within a site, every
column has exactly one D. An [idle pair](../UTMs/Binary14/Access/Sites.lean)
places both D commands in the same row. An active pair puts its odd D
in the next row. Its even D goes in the current or next row according
to the instruction bit. Since the site count is even, the
[first $H$ packed bits](../UTMs/Binary14/Access/Program.lean) are zero.
This accounts for $2^{47}$ alternating tape cells in the one-state example.

* **Odd indices** only select odd D positions. The lengths of the word
  instructions suffice. The [counting algorithm](../UTMs/Binary14/Access/Carry.lean)
  works from low bits to high bits, tracking two possible carry values.
* **Even indices** include both positions of a pair. Contributions in
  the same row cancel. Only the 17 fixed words of the
  [lookup construction](Binary14.md#programming-the-lookup) can matter.
  Each [group of $J$ tiles](../UTMs/Binary14/Access/Groups.lean)
  shares one lookup. A [prefix XOR table](../UTMs/Binary14/Access/Cache.lean)
  handles the constant runs of its code. The [high](../UTMs/Binary14/Access/High.lean)
  and [low](../UTMs/Binary14/Access/Low.lean) address tests combine
  to give the [full program reader](../UTMs/Binary14/Access/Even.lean).

### The rest of the tape

Each [finite word](../UTMs/Binary14/Access/View.lean) has a length and
a function for reading individual cells. Concatenation selects the
side containing the address. Substitution of equal-sized blocks uses
quotient and remainder to select a block and the position in it.
This gives direct access to [both stacks, the packet labels and the
phase bits](../UTMs/Binary14/Access/Packets.lean), even when their unary
expansion would exceed available memory.
