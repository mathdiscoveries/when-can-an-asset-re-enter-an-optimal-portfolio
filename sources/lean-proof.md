# Where the Lean proofs differ from `proof.md`

The Lean proofs follow `proof.md` unless a section below says otherwise. Section numbers are those
of `proof.md`. File names are in the folder `CovarianceBlocksPortfolioReentry/`.

## The budget constraint (Section 1, `Basic.lean`, `Path.lean`)

The optimal portfolio exists because the set of portfolios is compact. The decreasing
homeomorphism between the two parameter intervals is not constructed. An optimal portfolio at
`t > 0`, multiplied by `D` and divided by `t`, solves (1) for the data `(μᵢ + u) / dᵢ` with some
real `u` (`IsOptimal.exists_sol`). A larger `t` belongs to a smaller `u` (`exists_sol_order`).
Conversely, a nonzero solution of (1) on the line gives an optimal portfolio (`IsSol.isOptimal`).
Continuity is proved directly for the optimal portfolio as a function of `t` (`continuous_path`).

Stability of a support under small changes of the data (`IsStrictSol.eventually`) uses a linear
solution operator for the equations on a set of coordinates. No inverse of a principal block is
used. That a whole support occurs on an interval is proved by interpolating two portfolios with the
same support (`held_const_between`).

## Allowed components (Section 2, `Lcp.lean`, `Blocks.lean`)

The series for the inverse of an M-matrix is not used. Both types rest on one comparison principle
(`nonpos_of_zmatrix`) for a positive definite matrix `A` whose rows in a set `K` have nonpositive
off-diagonal entries and vanish outside `K`. If `(Ax)ₖ ≤ 0` at every `k` in `K` with `xₖ > 0`, then
`x ≤ 0` on `K`.

- For type B it is applied to `C`. The solution increases with the data (`mono_of_typeB`).
- For type A it is applied to the inverse of `C` and the vector `C(x − x')`. Let `x` be the solution
  and let `x'` be a feasible vector. Then `Cx ≤ Cx'` on the component. If `x'` has a positive
  coordinate with zero gap, then `x` is positive at that coordinate (`pos_of_typeA`).

Interval holding on a type A component follows by taking for `x'` a convex combination of two
solutions. That an asset in `T(C,D)` never leaves as `u` grows follows by adding to a solution a
multiple of the solution for the data `1 / dᵢ`. The concave functions `gᵢ` of `proof.md` are not
introduced. The two steps are `sol_interval` and `sol_persist`. That an asset outside `T(C,D)` is
absent for large `u` is replaced by the continuity of its gap near `t = 0` (`continuous_gap`), used
inside `exists_returns_count_ge`.

## Excluded components (Section 3, `Necessity.lean`)

The reduced matrix `H` of (8) is replaced by two vectors. `F` is the unit vector of `i` minus the
regression of `i` on `S`, and `F'` is the same for `j`. The entries of `H` are coordinates of `CF`
and `CF'`. The condition on the regression row says that `F` has a negative coordinate in `S`. The
rest of the construction is that of `proof.md`. The final choice of rational returns avoids the
finitely many ties between two returns (`Generic.lean`). The construction is
`exists_reentry_of_elimination`. Its auxiliary steps and perturbations are real numbers, and
`exists_returns` then picks pairwise distinct rational returns `μ` whose rescaled vector `D⁻¹μ`, with
entries `μᵢ / dᵢ`, lies in the open set that results. For a component with both signs the vectors come from `exists_reentry_of_mixed`. For a nonnegative component that fails type A
they come from `exists_reentry_of_inverse_pos`, which reads the sign off a column of the inverse of
`C`.

## The count (Section 4, `Count.lean`, `Attain.lean`)

*Upper bound.* Assume that every component has type A or type B. The endpoints of the holding
intervals are not counted. For each `t > 0` let `E(t)` be the set of assets that are held at some
`s` with `0 < s ≤ t`, and let `G(t)` be the set of assets that are held at no `s ≥ t`. Both sets
grow with `t`. By interval holding, the held assets are those in `E(t)` and not in `G(t)`. So
`|E(t)| + |G(t)|` determines the set of held assets along the path. This number is at least
`|T(C,D)|`, since every asset of `T(C,D)` lies in `E(t)` or `G(t)`, and at most `2n − 1`, since some
asset is held. This leaves `2n − |T(C,D)|` values. The theorem is `heldSetCount_le`.

*Lower bound.* The returns are chosen as in `proof.md`. Then each asset outside `T(C,D)` has a last
zero before the parameter at which all assets are held, and each asset except the one with the
largest return has a first zero after it. These `2n − 1 − |T(C,D)|` parameters are distinct. The set
of held assets is constant just after every parameter (`exists_right_germ`). The sets just after `0`
and just after each of these parameters are pairwise different. This part holds for every positive
definite rational `C` on at least one asset and all positive rational scales, whatever the types of
the components. The theorem is `exists_returns_count_ge`. The returns come from
`exists_generic_returns`, where `degenerateData_sup_ne_top` shows that each excluded subspace is
proper, without computing its codimension.

*Range of `T(C,D)`* (`Ties.lean`). The construction is that of `proof.md`. The entries of `C` on a
type A component are strictly positive. In Lean, a zero entry would force zeros in its column
throughout the component, including on the diagonal (`typeA_pos`).

## The family with no failing proper block (Section 5, `BlockTest.lean`, `Family.lean`)

No inverse and no elimination is computed. A nonnegative block has type A as soon as every solution
of its equations for a unit vector is nonpositive at the other coordinates (`typeA_of_solve`). For
the matrices of the family the equations are solved in terms of the sum of all coordinates. Positive
definiteness is read off from the quadratic form. The re-entry construction is applied to the first
two assets with the vectors `F = (1, 0, −c, …, −c)` and `F' = (0, 1, −c, …, −c)`, where
`c = 1 / (m + 1)`. The definiteness is `hiddenBlockCov_posDef`. The signs of the solutions on a
proper block with both exceptional assets are `hiddenBlock_signs`, and type A for all nonempty
proper blocks is `hiddenBlockCov_typeA`. Re-entry for the full matrix is `hiddenBlockCov_reentry`.
It applies `exists_reentry_of_elimination` to `F` and `F'`, so the strict sign of the inverse entry
of the full matrix is not needed.

## The instances (Section 6, `ThreeAsset.lean`, `FourAsset.lean`)

For three assets the optimal portfolio is written as an explicit affine function of `t` on each of
the five intervals and checked with the first-order conditions. For four assets the three rational
solutions of the table are checked and the stability statement is applied. Type A for the
three-asset blocks is proved with `typeA_of_solve`, and the failure for the full block with an
explicit inverse. The theorems are `threeAsset_isOptimal` and `threeAsset_held₁` to
`threeAsset_held₅` for three assets. For four assets they are `fourAsset_sol₁` to `fourAsset_sol₃`,
`fourAssetCov_typeA_three`, `fourAssetCov_not_typeA` and `fourAsset_reentry`.

## The arguments of `proof.md`, one by one

The tables go through `proof.md` in order. Throughout, there are `n ≥ 2` assets, `C` is a rational
positive definite matrix, the scales are positive rational numbers and the returns are rational. In
Section 5 the family has `m ≥ 1`. The exact maxima are over pairwise distinct returns. Condition 2
says that every component of the graph of `C` has type A or type B. It is a hypothesis of
`sol_interval`, `sol_persist`, `held_between`, `held_before`, `heldSetCount_le`,
`exists_scale_of_set`, `exists_tieSet_eq_iff`, `isGreatest_heldSetCount_fixed_scale` and
`isGreatest_heldSetCount`, and one side of the equivalence `no_reentry_iff_blocks`.

"Proved" means that the named theorems prove the argument, possibly as a step inside them.
"Replaced" means that Lean takes another route, and the named theorems give the conclusion that is
needed. A formula or an intermediate statement in the first column of such a row need not be a
theorem in Lean.

### Section 1

| Argument in `proof.md` | In Lean | Theorems |
|---|---|---|
| Minimizer over `x ≥ 0` for every `q`: existence, uniqueness and conditions (1) | replaced | `IsSol` states (1) and `IsSol.unique` proves that (1) has at most one solution. Existence and the first-order conditions are proved for portfolios instead: `isCompact_portfolios`, `exists_isOptimal`, `IsOptimal.variational`, `IsOptimal.kkt`, `isOptimal_of_kkt`, `isOptimal_unique`. |
| Homogeneity of `x(q)`, inequality (2) and the Lipschitz bound | replaced | `IsSol.mono_pairing` proves `0 ≤ (q′ − q)ᵀ(x(q′) − x(q))`, and its proof passes through (2). `exists_coord_bound`, `continuous_path` and `continuous_gap` give continuity in `t`, which is what the later steps use. |
| Rational `b > 0` and `a` with distinct ratios give allowed data | proved | inside `exists_returns` and `exists_reentry_of_elimination`. |
| The zero solution occurs exactly for `u ≤ u_*` | replaced | `exists_path` gives an optimal portfolio at every real `t`, so no cutoff in `u` is needed. `IsStrictSol.mass_pos` gives positive mass for a strict solution with nonempty support. |
| The normalization (3) | proved | `IsSol.isOptimal` for a solution with positive mass, `IsOptimal.exists_sol` for the way back from `t > 0`, with `scaledCov_mulVec`, `sum_rescaled` and `gap_eq_of_mult`. |
| `m(u)` is strictly increasing | replaced | `mass_lt_of_param_lt` for two different solutions on the line, `param_lt_of_mass_lt` for the converse direction, `exists_sol_order` for optimal portfolios at `0 < t < t′`. |
| Limits of `m(u)` and the decreasing homeomorphism | replaced | `exists_path`, `IsOptimal.exists_sol`, `exists_sol_order` and `IsStrictSol.eventually_isHeldSet`. |
| The minimum-variance endpoint (4) and `T(C,D) = {i : yᵢ(b) = bᵢ}` | replaced | `exists_unit_sol` starts from the minimum-variance portfolio `v`, shows that `z = Dv/(vᵀQv)` solves (1) for `q = b`, and proves that `T(C,D)` is the set of `i` with `(Cz)ᵢ = bᵢ`. It uses `gap_zero` and `mem_tieSet_iff_gap`. The identity `vᵀQv = 1/m_b` of (4) is not proved separately. The compared theorem `mem_tieSet_iff` says that `i` lies in `T(C,D)` exactly when its marginal variance `(Qv)ᵢ` equals that of every asset held in `v`. |
| The description (5) of the parameters with a given support | replaced | `exists_solve`, `IsStrictSol.isSol` and `IsSol.unique`, without inverses of blocks. |
| Each whole support occurs on an interval, with finitely many pieces | replaced | `held_const_between` for the interval in `t`, `exists_right_germ` for a constant support just after each parameter. |
| Supports with strict gaps are stable | proved | `IsStrictSol.eventually`, `eventually_isHeldSet`, `IsStrictSol.eventually_isHeldSet`. |

### Section 2

| Argument in `proof.md` | In Lean | Theorems |
|---|---|---|
| Separation over the components | proved | `comp_zero`, `comp_zero'`, `sol_unique_on`, `inverse_zero_off`, `block_mul_block`. |
| Nonnegative inverses of principal blocks, and strictly positive inverses in the connected case | replaced | `nonpos_of_zmatrix` for the comparison steps, `typeA_pos` for the strictly positive entries of `C` on a type A component. |
| On a B block every coordinate is nondecreasing | replaced | `typeB_row` and `mono_of_typeB`, without active slopes. |
| All vertices of a B block belong to `T` | proved | `typeB_subset_tieSet`. |
| Leastness of `y(q)` in (6) on an A block | proved | as the first step inside `pos_of_typeA`. |
| Subadditivity and convexity of `yᵢ`, concavity and superadditivity of `gᵢ`, formula (7) | replaced | `pos_of_typeA`, applied in `sol_interval` to a convex combination of two solutions and in `sol_persist` to a solution plus a multiple of the solution for the data `1 / dᵢ`. |
| Under condition 2 each asset is held on an interval | proved | `sol_interval` along `u`, `held_between` for `t > 0`, `no_reentry_iff_blocks`. |
| Under condition 2 an asset in `T` never leaves as `u` grows | proved | `sol_persist` along `u`, `held_before` for `t > 0`. |
| An asset outside `T` is absent for all large `u` | replaced | `mem_tieSet_iff_gap` and `continuous_gap`: its gap is positive at `t = 0` and so near `t = 0`. The step is inside `exists_returns_count_ge`. |

### Section 3

| Argument in `proof.md` | In Lean | Theorems |
|---|---|---|
| The reduced matrix `H` in (8), `α, β > 0` and `αβ > γ²` | replaced | `exists_residual`, `sum_eq_at` and `bilin_comm`. The inequalities are proved inside `exists_reentry_of_elimination`. |
| A component with both signs | proved | `exists_reentry_of_mixed`, with `supp_subset_of_closed` for the walk and `exists_reentry_of_pair` for `S = {k}`. |
| A nonnegative component failing type A, by block inversion | replaced | `exists_reentry_of_inverse_pos`, with `typeA_supp_iff`. There `S` is the set of all assets except `i` and `j`. |
| The two cases exhaust the excluded components | proved | `exists_reentry`. |
| The choice of `b` and `a`, and the two outer solutions | proved | inside `exists_reentry_of_elimination`, with `small_step`. |
| The perturbation, and rational intercepts off the ties | replaced | `IsStrictSol.eventually` with real auxiliary choices, then `exists_rat_avoid` and `exists_returns` for rational and pairwise distinct returns. |
| The three intervals of presence, absence and presence | proved | `IsStrictSol.eventually_isHeldSet` and `reEnters_of_eventually`. The violation of interval holding is `ReEnters.not_ordConnected`. |

### Section 4

| Argument in `proof.md` | In Lean | Theorems |
|---|---|---|
| The bound by counting finite endpoints | replaced | `heldSetCount_le`, with the sets `E(t)` and `G(t)`. |
| Intercepts with full support at `u = 0` | proved | inside `exists_generic_returns`. |
| The excluded subspaces have codimension two | replaced | `degenerateData_sup_ne_top`: the subspace together with the direction `b` is still proper. |
| At most one index has zero weight and zero gap | replaced | `exists_generic_returns`, at positive `t`, with `exists_rat_avoid` and `exists_returns`. |
| Every endpoint has zero weight and zero gap | proved | `exists_zero_left`, `exists_zero_right`, `eq_zero_of_right`, `eq_zero_of_left`, for the endpoints that are used. |
| Which assets enter and exit, and all supports are distinct | replaced | `exists_returns_count_ge`, with `exists_absent_large`, `held_const_between` and `exists_right_germ`. It gives at least `2n − \|T(C,D)\|` supports. |
| The exact maximum for fixed `C` and `D` | proved | `isGreatest_heldSetCount_fixed_scale`. |
| Every A component has an index in `T` | proved | `supp_inter_tieSet`, for every component. |
| `C_K` is strictly positive, by connectivity of the graph of the inverse | replaced | `typeA_pos`. |
| Realization of every permitted set | proved | `exists_scale_of_set` and `exists_tieSet_eq_iff`. |
| The minimum `\|T\| = c_A + n_B` and the maximum for fixed `C` | proved | `exists_min_subset` and `isGreatest_heldSetCount`. |

### Section 5

| Argument in `proof.md` | In Lean | Theorems |
|---|---|---|
| Submatrices that omit one of the first two indices | replaced | `hiddenBlock_mulVec` and the last case of `hiddenBlockCov_typeA`, through `typeA_of_solve`, without the inverse of `(I + J)/2`. |
| Eigenvalues of the reduced pair block and positive definiteness | replaced | `hiddenBlock_threshold` and `hiddenBlockCov_posDef`, by a bound for the quadratic form. |
| Sign of the inverse entry for the pair when `k < m` | replaced | `hiddenBlock_signs` and `hiddenBlockCov_typeA`, which give the nonpositive sign that type A needs. |
| Strictly positive inverse entry for the pair in the full matrix | replaced | `hiddenBlockCov_reentry`, which shows `(CF)₁ < 0` for the explicit vector `F`, with coordinates numbered from `0`, and applies `exists_reentry_of_elimination`. |
| Strictly negative cross block and the remaining block of the inverse | replaced | `hiddenBlock_signs` and `hiddenBlockCov_typeA`, which give the nonpositive signs that type A needs. |
| For every `k`, type A for all nonempty principal blocks of at most `k` assets does not prevent re-entry | proved | `no_bounded_block_test`. |

### Section 6

| Argument in `proof.md` | In Lean | Theorems |
|---|---|---|
| Three assets: leading principal minors | replaced | `threeAssetCov_posDef`, by sums of squares. |
| Three assets: the data and the failed test | proved | `threeAssetScale_pos`, `threeAssetReturn_injective`, `threeAssetCov_connected`, `threeAssetCov_not_blocks`. |
| Three assets: the table of knots in `u`, interpolation and the last slope | replaced | `threeAsset_isOptimal` and `threeAsset_held₁` to `threeAsset_held₅`, which verify explicit portfolios on the five open intervals of `t`. The compared theorem is `threeAsset_reentry`. |
| Four assets: eigenvalues | replaced | `fourAssetCov_posDef`, by sums of squares. |
| Four assets: type A for each triple | replaced | `fourAssetCov_typeA_three`, through `typeA_of_solve`. |
| Four assets: the full block has neither type | replaced | `fourAssetCov_not_typeA`, from an explicit inverse with a positive off-diagonal entry, and `fourAssetCov_not_typeB`. Connectivity is `fourAssetCov_connected`. |
| Four assets: the data and the order of the returns | replaced | `fourAssetScale_pos` and `fourAssetReturn_injective`. Only distinctness of the returns is needed. |
| Four assets: the three solutions, their times and stability | proved | `fourAsset_sol₁`, `fourAsset_sol₂` and `fourAsset_sol₃` for the solutions, with strict signs for the nonzero gaps, and `fourAsset_reentry` for the times and neighborhoods. |
