# Twelve universal tables with fourteen states and two symbols

Keep the [published machine](../README.md#machine) and replace only the
three entries below. For instance, the last two rows put the output
directly beside the halted head. All twelve tables start in L and have
their only halt at C reading 0. They run the same cyclic queue program
and use the same compiler. [Twelve more tables](Binary14Boundary.md)
also change how the machine turns at the left end of the program.

| F on 0 | F on 1 | C on 1 | Extra moves | Moves on `111010110110011` |
|:---:|:---:|:---:|---:|---:|
| 0RC | 0LC | 1LL | 0 | 640 |
| 0RC | 0LC | 1RL | $2(a+b)$ | 668 |
| 0RC | 0LL | 1LL | 0 | 640 |
| 0RC | 0LL | 1LM | $2b$ | 644 |
| 0RC | 0LL | 1RL | $2b$ | 644 |
| 0RC | 0LL | 1RM | $2(b+z)$ | 646 |
| 0RC | 0LM | 1LL | 0 | 640 |
| 0RC | 0LM | 1LM | $2b$ | 644 |
| 0RC | 0LM | 1RL | $2b$ | 644 |
| 0RC | 0LM | 1RM | $2(b+z)$ | 646 |
| 1RC | 0LL | 1LF | 0 | 640 |
| 1RC | 0LM | 1LF | 0 | 640 |

Count these visits **on the first table**. The number $a$ counts F
reading 1. The number $b$ counts F reading 0 with a 1 immediately to
the right. Of those $b$ visits, $z$ have a 0 after that 1.
The [timing theorem](../UTMs/Binary14/Routes/Timing.lean) gives these
differences for every halting tape started in L. The first, third and
seventh tables agree [at every step](../UTMs/Binary14/Variants.lean)
on head position and tape. Five tables have the same total time.

## Try the differences

Open the [offline explorer](../tools/explore_binary14.html) and select
**First F01**. The head is on the 0 at step 66. Choose `1RM` under
**Route**. After two moves the head is on the bit following 01.
Try `1LF` instead. The table now also writes 1 at F on 0. During
an ordinary return, F erases this temporary 1.

Select **End** and switch between `1LL` and `1LF`. The latter leaves
the extra 1 on the tape because C halts before F can erase it.
Both tables halt after 640 moves and 11 occurrences of D0. The usual
readout sees ten ones starting two cells left of the head. The last
two tables also allow a simpler starting position. Count from the cell
immediately to the left of the head and subtract one. Here the count
is eleven.

Lean [checks all 28 entries and the exact halt time](../UTMs/Binary14/Routes/Example.lean)
for each table on the same fifteen bits. On this input $(a,b,z)=(12,2,1)$.

## What was searched

Allow either write at F on 0, with direction right and destination C.
Allow any defined action at F on 1 and C on 1. This gives
$2\cdot56^2=6272$ tables. In each test, start in F scanning cell 0,
with cell $-1$ set to 1. The bits starting at cell 0 are `10`, `010`
or `011`. All other cells are blank. Within eight moves the machine
must reach L at cell $-2$, having cleared cell 0 and left all other
cells unchanged.

The [Lean search](../UTMs/Binary14/Routes/Search.lean) evaluates the
three tests in the kernel. It compares finite lists exactly, including
the represented blanks in the tests. The twelve rows are exactly the
solutions of this bounded search. Other choices of instructions, longer
returns and other simulations remain open.

## Why this proves universality

The finite search supplies the tables. The [local proof](../UTMs/Binary14/Routes/Local.lean)
checks their behavior with arbitrary bits on either side. Every entry to
F from D or Y follows a right move that wrote 1. This gives three cases.

* **F1** clears the bit and returns to L two cells left in two or four moves.
* **F01** leaves 01 in place and returns to the same position in four,
  six or eight moves.
* **F00** moves once into the halt, writing the first bit of the selected F0 entry.

The [simulation](../UTMs/Binary14/Routes/Simulation.lean) replaces a whole
return by one transition of a common system. It allows trailing blank
cells on the represented tape when a return inspects one more cell.
Each transition costs a positive number of moves. No return introduces
a D0 event.

Consequently [all twelve tables agree](../UTMs/Binary14/Routes/Universal.lean)
on halting, numerical output and final D0 count from **any tape started
in L**. This includes the [exported binary files](Binary14Compact.md).
The [same three fixed words](Binary14Fixed.md) and the same two readouts
work for all twelve. Varying the repetition count suffices to compute
every partial recursive function.

Run `python3 tools/check_routes14.py` for an independent search, both
small examples and a comparison of all tables on every input through
nine bits. The script compares the tape, head position, state and event
count at each common boundary for up to 192 moves of the reference table.
