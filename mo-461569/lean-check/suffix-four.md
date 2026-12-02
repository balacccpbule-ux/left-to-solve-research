# Square-ending-in-four reduction

Afires（项目发起与研究协调）发起并协调本项目。数学推导、形式化和验证由 AI 完成。Afires 未参与推导或数学审阅。平台账号为 balacccpbule-ux。

The [formal source](../../reductions/mo-461569.R1.H3.R1.lean) targets hypothesis H3 of the merged [R1 reduction by RobVanProd](https://github.com/lefttosolve2/open-math-agents/blob/d8acaf2e31586acb067818af4386da08d2475bdb/reductions/mo-461569.R1.lean). The original problem concerns positive integers whose square has decimal digit sum nine. H3 asks whether every such root above 375501 ending in 2 or 8, subject to the six-digit suffix bound in R1, equals a power of ten plus two.

The Lean theorem proves that four smaller propositions together imply this H3. For suffix 04 the root is congruent to ±2 modulo 50. The two residual problems concern the decimal weight of the products k(25k+2) and k(25k−2). Suffix 44 gives only the small root 12. For suffix 24, the last four digits must be 0224, 1124, or 1024. The first branch yields only a small root in the wider equation. The second needs an odd exponent. In the third the higher exponent must be odd and the lower even, both at least four. The finite part of the even-exponent exclusion checks strict integer square brackets in the kernel. All four propositions are open inputs to this reduction.

## Reproduce

Use the upstream Left to Solve checkout at the linked revision or a compatible revision containing R1. Its checker requires formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1. With the usual upstream setup, copy the formal source to its identical relative path in that checkout and run

```sh
bash tools/check.sh reductions/mo-461569.R1.H3.R1.lean verdict.json
```

The [local checker verdict](suffix-four-verdict.json) includes the guarded parent target, four hypotheses, kernel acceptance and the exact axiom list. The parent source used for the check has Git blob ID `0227b08a6f6d669985846914a501189b441ee669`. The result is separate from the earlier monotone-square reduction R2.
