# Calculating exact outcomes of large tapes

The `tape14` command can run the simulated source and calculate two
measurements of the physical fourteen-state machine when it halts.
The [bounded execution proof](../UTMs/Binary14/Result/Run.lean)
connects these measurements to the unbounded run on the full tape.
The command avoids constructing or scanning that tape.
For the smaller [four-position compiler](Binary14Compact.md), use
`lake exe tape14 --compact ---1LA 1 --run 1`. Its gap and D0 formulas
are different from the ones below.

* **Final gap** counts consecutive ones starting two cells left of the
  halted head and continuing left.
* **D0 events** count all transitions from D reading zero, including
  the final unsuccessful deletion.

For the [fixed input family](Binary14Fixed.md), **either number by itself
suffices**. The [counter theorem](../UTMs/Binary14/Fixed/Tally.lean)
proves functional universality when the observer counts D0 events
through the halt and never reads the final tape.

## Examples

Use `--run LIMIT` in place of the [tape windows](Binary14Access.md).
The limit counts simulated source transitions. It includes the preamble
for `--fixed` and `--wrap`. A halt exactly at the limit is recognized.

```sh
lake exe tape14 0LB1LB_1LC1LC_0RD1RD_------ 011 --run 3
```

The [source](../UTMs/Binary14/Result/Example.lean) prepends a low 1 to
the binary number 6 and halts after three steps. The command prints

```text
Halt after 3 simulated steps
Target D0 events  2221049834281775906002039949892780033
Target final gap  1250047954475858636612308988701179907
Answer  13
```

The D0 count is a lower bound on the number of physical transitions.
A single event can require many sweeps over the program and queue.

Try the two neighboring copy counts from the fixed family.

```sh
lake exe tape14 --fixed 6 --run 13
lake exe tape14 --fixed 7 --run 10
```

At **six copies**, the source halts after two preamble steps and
eleven inner steps. At **seven copies**, the source reaches the
[expanding sweep](../UTMs/Binary14/Fixed/Example.lean) after ten steps.
The proof of divergence applies to any run reaching that configuration.

Reducing either limit by one yields `Still running`. The
[fixed runner](../UTMs/Binary14/Fixed/Run.lean) guarantees that the
next scheduled observation on the physical machine will occur. The
eventual outcome remains open at that limit.

To see the numerical wrapper in action, use the short word `11`.

```sh
lake exe tape14 --wrap 11 --run 18
lake exe tape14 --from-events 562970430699863795052638185527243504426305150311727105
lake exe tape14 --unwrap 316670867268673384717127835661752866152143910510526467
```

The first command gives 223 copies, seven preamble steps, eleven inner
steps and an inner gap of 1. The second reconstructs the outer gap from
the event count. The last recovers the inner gap from the outer one.
For a longer check, `lake exe tape14 --wrap 111010110110011 --run 660`
reproduces the gap of 10 from the 640-step table coverage example.

## Why the event count works

Let $s$ be the initial letter count, $t$ the number of source steps,
$y$ the source's final numerical answer, and $S$ the number of physical
cells in one counter unit. The number of completed packets is

$$
p = 1712s \cdot 8^t + y - 496s.
$$

One packet consumes $18S$ cells in a full program period of $32S$
D0 events. The last partial packet takes $17S$ cells, each processed by
a deletion. The machine attempts one more deletion and halts.
The [counting proof](../UTMs/Binary14/Observe/Total.lean) follows that
last deletion through the physical transition table.

The two measurements obey these
[exact equations](../UTMs/Binary14/Observe/Measure.lean), where $b$ is
the initial offset in packets.

$$
E = (32p+17)S + 1, \qquad G = (18(b+p)+17)S + 3.
$$

For the fixed family $b=0$ and $S=2^{101}$. Both multipliers of $S$
are odd. Remove all factors of two from $E-1$ to get $m=32p+17$.
Then $p=\lfloor m/32\rfloor$ and $S=(E-1)/m$. These recover $G$
without the copy count or source program. This is the calculation
performed by `--from-events`.

The general numerical compiler uses $b=496s$. Its output decoder
[reads the gap directly](Binary14Output.md). The conversion
`--from-events` is for the zero-offset inputs `--fixed` and `--wrap`.

The [external counter](../UTMs/Binary14/Observe/Tally.lean) has no
effect on transitions. Lean proves that its partial result is defined
exactly when the physical machine halts. This also covers divergence,
including runs with only finitely many events.

## Verification

Run the following checks after fetching the Mathlib cache.

```sh
lake --wfail build tape14
lake exe tape14 --check
python3 tools/check_runner.py
```

The [Python test](../tools/check_runner.py) uses a separate simulator
with a set of occupied tape cells. It compares the command's results
against random binary machines, the first 96 copy counts and several
wrapped words. The Lean proofs apply to arbitrary source machines,
copy counts and step limits. The command parser and output formatting
are covered by the executable tests.
