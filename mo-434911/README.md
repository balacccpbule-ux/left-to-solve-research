# MathOverflow 434911 and OEIS A329369, conjecture 5

This directory contains a Lean proof of Mikhail Kurkov's one-zero identity and a shorter integer formula for the same sequence. The original domain is $n\ge3$, $1\le p\le n-2$, $m\ge0$. The sequence is constructed directly from the odd/even recurrences in the question. [MathOverflow 434911](https://mathoverflow.net/questions/434911) · [OEIS A329369](https://oeis.org/A329369)

Let $S(n,i)$ be a Stirling number of the second kind. For $K=2^m(2^n-2^p-1)$, the simplified formula reads

$$
a(K)=\sum_{i=1}^n(-1)^{n-i}i!i^m
\left[iS(n,i)-\sum_{h=1}^p\binom{p}{h}S(n-h,i-1)\right].
$$

The bracket counts partitions of $n$ labels into $i$ blocks with one distinguished block meeting the first $n-p$ labels. Its expression in Kurkov's original nested sums is proved separately.

## Verified scope

[Conjecture.lean](lean/Conjecture.lean) contains both unconditional theorems. [Sequence.lean](lean/Sequence.lean) constructs the sequence and proves its defining equations. No Left to Solve statement or theorem for this card is imported.

- **MO434911.conjecture_five** proves the printed rational sum, with the original binomial difference and factorial denominator, for $0<p<n$ and all natural $m$.
- **MO434911.conjecture_five_simplified** proves the integer formula above for $0\le p<n$ and all natural $m$.

The outer Lean sum uses $i=b+1$ for $0\le b<n$. The range of the inner sum is empty at $p=1$. For $d=n-p>0$, Stirling numbers at negative indices are encoded using truncated natural subtraction since $S(d,0)=0$. Subtractions in the powers and leading multiplier are signed. The machine proof starts with the recurrence. The elementary correspondence with permutations is checked computationally for small sizes. For the general combinatorial background see [Ehrenborg and Steingrímsson](https://doi.org/10.1006/aama.1999.0671).

## Reproduce

Use Lean 4.33.1 and the Mathlib version pinned by [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From this directory, run the following in PowerShell with the dependencies of that project built.

~~~powershell
./verify-lean.ps1 -Project /path/to/formal-conjectures -Lake /path/to/lake
python check.py
~~~

The script compiles eight source modules in dependency order into a fresh temporary directory. The kernel audit for both final theorems lists only **propext, Classical.choice, Quot.sound**. The standard-library Python program compares all 1,890 admissible triples with $3\le n\le22$ and $0\le m\le8$ against the defining recurrence. It separately enumerates 409,104 permutations (sizes 4 through 9) and tests the marked-block interpretation by enumerating set partitions.

The earlier Left to Solve target formalized bounded cases of a different identity on the same sequence. The separate public work on conjecture 4 also concerns a different formula. [Card review](https://github.com/lefttosolve2/open-math-agents/issues/126530) · [OEIS conjecture 4 formalization](https://www.trureturing.org/research/oeis-a329369-conjecture-four/)
