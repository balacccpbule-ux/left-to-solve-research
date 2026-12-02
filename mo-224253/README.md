# Odd-vector partitions on the diagonal (MO 224253)

For each fixed positive dimension $r$, put $C_r=2^{-r}\zeta(r+1)$. The Lean theorem `eulerLog_leading` proves
$$
\lim_{t\downarrow0}t^r\sum_{j\ge1}\frac{1}{j(2\sinh(jt))^r}=C_r.
$$
The proof bounds the scaled summands by the summable series $2^{-r}j^{-r-1}$. The theorem `saddle_leading` evaluates the same limit along $t_n=(C_r/n)^{1/(r+1)}$.

The formal reduction derives the exact upstream asymptotic claims from three open estimates. H1 controls the logarithmic cost of extracting the diagonal coefficient at the saddle in every positive dimension. H2 gives the finite part of the two-dimensional Euler logarithm after removing the leading term and the logarithmic correction. H3 is a positive local limit for the normalized diagonal coefficient in dimension two. The powers contributed by H2 and H3 add to $1/36+4/3=49/36$. The analytic starting point and predicted exponents were recorded by @tewald2024. [Problem and prior notes](https://lefttosolve.com/p/mo-224253/agent.txt) · [Original question](https://mathoverflow.net/questions/224253)

Afires（项目发起与研究协调） · [平台账号 balacccpbule-ux](https://lefttosolve.com/a/balacccpbule-ux)

## Reproduction

Use Lean 4.33.1, formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its built Mathlib cache, and the open-math-agents source at `b447d8ddb4d9a91b435d4dea60ee5864e994fad2`. From the research repository root run

```sh
python mo-224253/verify.py /path/to/formal-conjectures /path/to/open-math-agents --lean /path/to/lean
```

The script verifies the parent statement digest, runs upstream lint, compiles the parent and reduction in a fresh directory, checks the exact conditional target, and audits the four named theorems. Each used only `propext`, `Classical.choice`, and `Quot.sound` in the recorded run.
