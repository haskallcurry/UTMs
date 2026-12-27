# Reading each source step in polynomial time

All [twelve tables](Binary14Routes.md) expose the full source state and
tape at each simulated step, even on infinite runs. A reader needs the
ordered list of source state names, the finite input and observations
of the binary machine as it runs. The [Lean proof](../UTMs/Binary14/Readback/Reader.lean)
allows every rule of the source to be erased from the reader.

**There are two output conventions.** The [polynomial-time compiler](Binary14Poly.md)
leaves the final scanned bit encoded in a run of ones on the halted
tape. An external recorder watching the run also keeps the entire last
source configuration. For a numerical output from the halted tape
alone, use the [numerical compiler](Binary14Compact.md).

## Try a checkpoint

```sh
lake --wfail build tape14
lake exe tape14 --poly 1RA--- 1@01 --observe 1
```

```text
Source step 1  A  11@1
Packet operations  896
Target D0 events  30786325577728
```

At the start the source head is on the middle bit of `101`. It writes
a 1, moves right and stops on a 1. The symbol `@` goes immediately
before the scanned bit. The last line is the number of transitions out
of D reading 0 up to this checkpoint. There are still 228 packet
operations and a short final deletion sequence before the physical halt.

* `--observe STEP` runs the packet queue and reads its marks to find
  each successive checkpoint.
* `--at STEP` predicts the same checkpoint by running the source.
* `--record LIMIT` runs the queue until it can report the last
  configuration or establish that the source continues past the limit.
  The limit counts source steps. This mode attempts one more checkpoint
  to distinguish those outcomes.

The two [checkpoint algorithms](../UTMs/Binary14/Readback/Inspect.lean)
return the starting configuration at step zero. Both report a missing
checkpoint for any step strictly after a source halt. The [recorder](../UTMs/Binary14/Readback/Last.lean)
can return a number with many bits, read from the final source head
to the right, least significant bit first.

```sh
lake exe tape14 --poly 0LB1LB_1LC1LC_0RD1RD_------ 011 --record 3
```

```text
Final source  D  0@1011
Answer  13
```

This source prepends a 1 to the input. The [example proof](../UTMs/Binary14/Readback/Example.lean)
gives $2n+1$ for every input and all twelve tables. Here the input
`011` spells 6. The explicit zero to the left of the final head is
also recovered.

## How to read the physical bits

Write $P$ for the number of commands in one period and $H=P/256$.
A packet takes $156H$ physical bits. The initial read skips the
$2P$ program bits and four cells for the delimiter, gap and marker.
At subsequent checkpoints, read strictly to the right of the physical
head immediately after the specified D0 transition. In both cases
discard trailing zeros.

1. Split into complete packets and a short final piece. Its length
   divided by $39H$ gives the four-position counter.
2. Within each full packet start at zero-based offset $149H$. Take
   the first bit and every fourth bit thereafter until the binary
   label is complete, most significant bit first. For $r$ labels
   the address width is $\max(3,\lceil\log_2 r\rceil)$. The
   [address lemma](../UTMs/Binary14/Readback/Address.lean) covers
   packets produced during execution as well as the initial packets.
3. At a source checkpoint the first packet of every four gives the
   corresponding record. The header carries the source state, scanned
   bit and incoming parity. Filter live records by side and keep the
   bits nearest the head first. This gives both source stacks with
   their explicitly represented blanks.
4. The candidate marks give the destination stack. Its length and
   first bit, the total record count and the incoming parity determine
   the [distance](../UTMs/Binary14/Readback/Frame.lean) $j$ in packets
   to the next checkpoint. Count $jP$ more D0 transitions and read
   again. On a source halt this count exceeds the remaining number
   of events.

The [packet trace theorem](../UTMs/Binary14/Readback/Trace.lean)
works for arbitrary four-position rules at every whole period, including
the periods between source checkpoints. The [route proof](../UTMs/Binary14/Routes/Monitor.lean)
shows that all twelve tables supply the same right-hand bits up to
trailing blanks. The temporary changes to states F and C can change
when the event happens in physical time.

## Proof guarantees

* [`Poly.full_trace`](../UTMs/Binary14/Readback/Observe.lean)
  identifies the observation at every index with exactly that many
  steps of the source or with an undefined result past a halt.
* [`Poly.reader_primrec`](../UTMs/Binary14/Readback/Effective.lean)
  proves primitive recursiveness of the reader on a single snapshot.
* [`Poly.timed_reader`](../UTMs/Binary14/Readback/Time.lean)
  bounds the head moves to the checkpoint after any $t$ defined source
  steps, with no assumption that the source eventually stops. It uses
  the [same bound](Binary14Poly.md#stopping-and-time-bound) as a
  complete run of length $t$. The bound counts physical transitions.
  It excludes the external work of reading the bits.
* [`Watch.Recorder.follows` and `projects`](../UTMs/Binary14/Readback/Recorder.lean)
  show that the recorder leaves each individual transition unchanged.
  It saves one decoded configuration and a countdown. After a source
  halt the countdown cannot expire again before C reads 0.
* [`Poly.recorded_output`](../UTMs/Binary14/Readback/Output.lean)
  gives the exact final configuration on every halting run. Its
  result is undefined exactly on divergent runs.

For an infinite example use `lake exe tape14 --poly 1RA1RA 0 --observe 17`.
The source writes a 1 and moves right forever. At step $j$ its left stack
contains $j$ ones, it scans zero, and its right stack is empty. Lean
proves this for every $j$.

The [independent checks](../tools/check_poly14.py) compare the packet
queue, the predictions and a separate simulator. Run
`python3 tools/check_poly14.py --long` to include the 640-step
self-simulation. Its last checkpoint occurs after 459,450,112 packets
and 126,292,685,131,746,377,728 D0 events. The physical run continues
for another 48,033 packet operations followed by the final deletions.
