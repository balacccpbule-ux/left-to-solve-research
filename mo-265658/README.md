# MO 265658 — a sharp bound for the numerical block inequality

Afires（项目发起与研究协调） · [@balacccpbule-ux](https://github.com/balacccpbule-ux)

The second question asks when the sum of $2^{t_i}(n_i-t_i)^p$ over the blocks of a connected graph is strictly less than $n^p$, where $p=281/100$. Here $n_i$ is the order of block $i$ and $t_i$ counts its cut vertices. The algebra below applies to a fixed realizable block-cut incidence tree. The first question, characterizing which incidence data can be realized, has a separate proposed Lean statement. Singh, Vijay and Bapat study a related complexity bound using the full block sizes in their Eq. (6). [Original question](https://mathoverflow.net/questions/265658) · [First-question submission](https://github.com/lefttosolve2/open-math-agents/pull/116927) · [Related complexity bound](https://arxiv.org/pdf/1810.04670#page=8)

## Largest possible left-hand side

Suppose there are at least two blocks. Write $c$ for the number of distinct cut vertices. Counting the edges of the block-cut tree gives $c=1+\sum_i(t_i-1)$. Each private vertex belongs to exactly one block. A block of order at least two must have at least $b_i=\max(0,2-t_i)$ private vertices. Write its actual private count as $b_i+u_i$. At fixed graph order $n$ there are $R=n-c-\sum_i b_i$ surplus vertices to distribute. Every nonnegative integer allocation summing to $R$ can be realized on the fixed incidence tree by making each block a clique on its prescribed cut vertices and its allocated private vertices.

Set $w_i=2^{t_i}$ and $B=\sum_i w_i b_i^p$. For $R>0$, the exact largest left-hand side is

$$
B+\max_i w_i\big((b_i+R)^p-b_i^p\big).
$$

**All maximizers** put the entire surplus into one block whose displayed gain is maximal. Ties allow several choices of that block. Splitting a positive surplus between two blocks gives a strictly smaller sum. At $R=0$ the sole allocation has value $B$. For a single block the original two sides are equal.

To see the bound, compare each function $z\mapsto (b_i+z)^p$ with its chord from $0$ to $R$. Multiply by $w_i$ and sum. The gain over $B$ is at most the weighted average of the possible single-block gains, using weights $u_i/R$. Strict convexity gives strictness whenever some $u_i$ lies strictly between $0$ and $R$. Assigning all the surplus to a largest-gain block attains the formula. This argument works for every real $p>1$.

Thus the original strict inequality holds for **every** allocation at that order exactly when the displayed maximum is less than $n^p$. Only two kinds of gains need to be compared. A leaf block has gain $2((1+R)^p-1)$, and an internal block has gain $2^{t_i}R^p$. For $k$ blocks sharing a single cut vertex, the maximum is $2(k-1+(1+R)^p)$.

For the specific exponent $281/100$, the maximizing type can be read off from integers alone. If there are internal blocks, let $T$ be the largest internal cut count.

| $T$ | A leaf block maximizes when | An internal block with $t_i=T$ maximizes when |
|---|---|---|
| 2 | $1\le R\le3$ | $R\ge4$ |
| 3 | $R=1$ | $R\ge2$ |
| 4 or greater | Never | Every $R\ge1$ |

There are no ties between the two types at positive integer budgets. Dividing the leaf gain by $R^p$ gives $2((1+1/R)^p-(1/R)^p)$. It decreases strictly with $R$ because the function $x\mapsto (1+x)^p-x^p$ has positive derivative on $x\ge0$. The endpoint comparisons in the table are certified by integer arithmetic. [Endpoint certificates](check_example.py)

## Which sizes work along a given direction

Write the numbers of private vertices as $h v_i$, with $v_i$ nonnegative integers, and use positive integer scales $h$ that give legal block sizes. Every nonzero private-count vector occurs in such a family, uniquely if its direction has greatest common divisor one. Set

$$
V=\sum_i v_i,\qquad D=\left(\sum_i 2^{t_i}v_i^p\right)^{1/p}-V .
$$

Taking the positive $p$th root reduces the source inequality exactly to $hD<c$. Equality occurs exactly when $hD=c$. For $c>0$ and $D\leq 0$, every feasible scale satisfies the strict inequality. For $D>0$, the feasible strict scales are precisely the integers $h<c/D$.

For example, glue two cliques of orders $h+1$ and $4h+1$ at one vertex. Their private counts are $h$ and $4h$. The strict inequality holds exactly for $1\leq h\leq6$ and reverses for every $h\geq7$. After dividing by $h^p$, the two sides are $2(1+4^p)$ and $(5+1/h)^p$. The supplied integer-power certificate places the left side strictly between $(36/7)^p$ and $(31/6)^p$. [Exact certificate](check_example.py)

## Reproduction and scope

The Lean file proves the allocation bound, all equality cases for positive surplus, the scale test, and their specializations to integer vertex counts with exponent $281/100$. The block-cut tree interpretation and the clique realization above are supplied as graph arguments. The ten audited Lean declarations use numerical profiles as their inputs.

In a Mathlib project with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, set `source_dir` to this directory and run

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$source_dir/BlockInequality.lean"
python "$source_dir/check_example.py"
```

[Lean proof](BlockInequality.lean) · [Kernel axiom report](axioms.txt)
