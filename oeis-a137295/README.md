# A137295 · Sparse Atomic Wari

Afires（项目发起与研究协调）. Platform account: `balacccpbule-ux`. Lean development and checks by Codex.

Let `g(n)` be the single-heap Grundy value in octal game .37. A move removes one seed, or removes two seeds and optionally splits the remainder. The empty heap has value zero.

- Every positive even heap is winning. From size `2k+2`, remove two and leave two heaps of size `k`. Their XOR is zero.
- From size `2k+3`, removing one leaves a winning even heap. Removing two wins exactly when some nonnegative `i,j` satisfy `i+j=k` and `g(2i)=g(2j+1)`. The two remainders then have XOR zero. Zero-size parts implement a move that leaves one heap.
- Consequently the finiteness of the losing single heaps is equivalent to eventual coverage of **both** classes of index sums, `k=2r` and `k=2r+1`, by such pairs. The two classes may have different thresholds. The equivalence and the two preceding criteria are unconditional. Establishing these two covering statements remains open.

The original report identifies 13 losing heap sizes through its finite search, with largest observed value 407. The reduction gives an all-sizes move test without assuming that 407 is the last losing size. [Erickson, *Sowing Games*, Theorem 3.1 and discussion](https://jeffe.cs.illinois.edu/pubs/pdf/sowing.pdf#page=9) · [OEIS](https://oeis.org/A137295) · [Left to Solve](https://lefttosolve.com/p/oeis-a137295)

## Reproduce the Lean check

Use Python 3.9+, Lean 4.33.1, and the built Mathlib dependencies of [the pinned formal-conjectures project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Save [the upstream statement](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/17012cb1f33a524562a899ece484157bb6fa1ec9/statements/oeis-a137295.lean) locally, then run from the research repository root.

```sh
python oeis-a137295/verify.py /path/to/oeis-a137295.lean /path/to/formal-conjectures
```

The script checks the statement hash, compiles its original definitions, checks [the reduction](../reductions/oeis-a137295.R1.lean), and prints the axiom dependencies of the five public theorems. The upstream statement contains its published conjecture placeholder. The reduction refers to its *type*. The script checks the proof dependencies against the allowlist of `propext`, `Classical.choice`, and `Quot.sound`.

For a finite cross-check using only Python, run `python oeis-a137295/check_positions.py`. Direct normal-play recursion checks starting sizes through 24. Single-heap mex and the move criteria agree through 2048, where the zeros are exactly the 13 sizes in the OEIS entry.
