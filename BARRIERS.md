# Scope of the formalization

**Remaining barriers: 0 of 11 compared theorems. External hypotheses: 0.**

All 11 compared theorems are proved from Mathlib. None takes a published result as a hypothesis.

## Conditions of the statements

These conditions belong to the theorems and are not gaps in the proofs.

- `C` has rational entries, its real form is symmetric positive definite, and there are at least two
  assets.
- The scales are positive rational numbers. The returns are rational. They are pairwise distinct
  wherever a theorem ranges over returns, except in `existsUnique_isOptimal`, which allows equal
  returns. `mem_tieSet_iff` and `exists_tieSet_eq_iff` concern the parameter `t = 0`, where returns
  play no role.
- `isGreatest_heldSetCount`, `isGreatest_heldSetCount_fixed_scale` and `exists_tieSet_eq_iff` assume
  that every connected component of the covariance graph has type A or type B.
- `exists_reentry_of_not_blocks` assumes that some component has neither type.
- `hiddenBlockCov_reentry` assumes `m ≥ 1`.

## What is not claimed

- An excluded block gives re-entry for some positive rational scales and pairwise distinct rational
  returns, not for all of them.
- The exact counts are maxima. Particular returns can give fewer sets of held assets.
- The count includes only sets of held assets that persist on a nonempty open interval of positive
  parameters.
- For matrices with a component of neither type no maximum is stated.
- The comparison with earlier work is not a mathematical claim and is not formalized.
