# When can an asset re-enter an optimal portfolio?

Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the finding
`when-can-an-asset-re-enter-an-optimal-portfolio`.

> Generated and checked by AI systems. No human mathematician has yet refereed the proof.

An investor holds nonnegative weights `w` that sum to one and maximizes

    t μᵀw − wᵀQw / 2,   Q = D C D,

where `t` is the weight on expected return. As `t` grows, an asset can leave the optimal
portfolio and later come back. The theorems say for which matrices `C` this never happens.

**Setting.** `C` is a symmetric positive definite matrix with rational entries on `n ≥ 2` assets.
`D` is diagonal with positive rational diagonal entries. The returns `μ` are rational and pairwise
distinct. Two different assets are joined when their entry of `C` is nonzero, and the components
are those of this graph.

- **Type A:** all entries of the block are nonnegative, and all off-diagonal entries of the inverse
  of the block are nonpositive. A single asset has type A.
- **Type B:** the block has at least two assets, and all its off-diagonal entries are nonpositive.

## Results

- **Classification** (`no_reentry_iff_blocks`). For all such `D` and `μ` and for every asset, the
  set of `t > 0` at which the asset has positive weight is an interval, possibly empty, if and only
  if every component has type A or type B.
- **Re-entry** (`exists_reentry_of_not_blocks`). If some component has neither type, then for some
  such `D` and `μ` some asset has positive weight on two open intervals of positive parameters that
  are separated by an open interval on which its weight is zero.
- **Exact maximum for fixed `C`** (`isGreatest_heldSetCount`). Assume that every component has type
  A or type B. Count the distinct sets of held assets that persist on a nonempty open interval of
  positive parameters. The largest count over all such `D` and `μ` is `2n − c_A − n_B`, and it is
  attained. Here `c_A` is the number of type A components and `n_B` is the number of assets in
  type B components.
- **Exact maximum for fixed `C` and `D`** (`isGreatest_heldSetCount_fixed_scale`). Under the same
  assumption, for fixed `D` the largest count over all such `μ` is `2n − |T(C,D)|`, and it is
  attained. Here `T(C,D) = {i : (Qv)ᵢ = vᵀQv}` for the minimum-variance portfolio `v`.
- **The set `T(C,D)`** (`mem_tieSet_iff`, `exists_tieSet_eq_iff`). For every such `C` and `D`, an
  asset is in `T(C,D)` exactly when its marginal variance equals that of every asset held in `v`,
  and every asset held in `v` is in `T(C,D)`. If every component of `C` has type A or type B, the
  sets that occur as `D` varies are exactly those that contain every asset of every type B
  component and at least one asset of every type A component.
- **Blocks of bounded size do not suffice** (`hiddenBlockCov_reentry`, `no_bounded_block_test`). For every integer
  `m ≥ 1` there is an explicit positive definite rational matrix on `m + 2` assets whose nonempty
  proper principal blocks all have type A, while some asset leaves and comes back for some such
  `D` and `μ`. So for every `k` some matrix passes the type A test on all nonempty principal blocks
  of at most `k` assets and still admits re-entry.
- **Two instances** (`threeAsset_reentry`, `fourAsset_reentry`). Explicit data on three and four
  assets for which the first asset leaves and comes back, with the sets of held assets.
- **Uniqueness** (`existsUnique_isOptimal`). For every such `C` and `D`, every real `t ≥ 0` and all
  rational returns, distinct or not, there is exactly one optimal portfolio.

An excluded block permits re-entry for some choices of `D` and `μ`. A particular portfolio path may
still have interval holdings.

## What is checked

- **Compared statements:** 11 of 11 are proved, comprising six theorems, one corollary,
  two supporting propositions and two worked examples (`0 sorry` outside
  `Challenge.lean`, `0 native_decide`, axioms `propext`, `Classical.choice` and `Quot.sound` only).
- **Comparison scope:** `comparator.json` lists 11 theorem names and no definition names.
  The local specification check covers 25 definition entries (23 handwritten and two generated).
  They receive no separate Palomar comparison credit. The 200 axiom reports on the proved library
  cover the 11 listed theorems and 189 supporting theorems.
- **External inputs:** none. No published result is taken as a hypothesis.
- **Verification:** the Lean kernel (`lake build`), the axiom list in
  `CovarianceBlocksPortfolioReentry/Verify.lean`, and the comparison files
  (`Challenge.lean`, `Solution.lean`, `comparator.json`).
- **Companion result page:** https://mathdiscoveries.org/results/when-can-an-asset-re-enter-an-optimal-portfolio

```sh
lake build
lake env lean CovarianceBlocksPortfolioReentry/Verify.lean
```

## Where to look

| File | Content |
|---|---|
| `Challenge.lean` | The definitions used in the compared statements, and those statements |
| `CovarianceBlocksPortfolioReentry/Defs.lean` | The same definitions for the library |
| `CovarianceBlocksPortfolioReentry/Main.lean` | The classification and the exact maxima |
| `CovarianceBlocksPortfolioReentry/Basic.lean`, `Path.lean` | Optimality conditions, uniqueness, continuity in `t` |
| `CovarianceBlocksPortfolioReentry/Lcp.lean` | The problem without the budget constraint |
| `CovarianceBlocksPortfolioReentry/Blocks.lean` | Interval holding for type A and type B components |
| `CovarianceBlocksPortfolioReentry/Necessity.lean` | Re-entry from a component of neither type |
| `CovarianceBlocksPortfolioReentry/Ties.lean` | The set `T(C,D)` |
| `CovarianceBlocksPortfolioReentry/Count.lean` | The upper bound for the count |
| `CovarianceBlocksPortfolioReentry/Generic.lean`, `Attain.lean` | Returns that attain the bound |
| `CovarianceBlocksPortfolioReentry/BlockTest.lean`, `Family.lean` | The family with no failing proper block |
| `CovarianceBlocksPortfolioReentry/ThreeAsset.lean`, `FourAsset.lean` | The two instances |
| `CovarianceBlocksPortfolioReentry/Sanity.lean` | Tests of the definitions and examples for the hypotheses |
| `sources/` | The statement, the written proof, notes on the Lean proof, and the search log. The raw search records that the log names are not included |

## Relation to known results

The sufficiency of nonpositive blocks is known. When all covariances between different assets are
nonpositive, the solution of the parametric linear complementarity problem is monotone for every
positive scaling (Cottle 1972; Cottle, Pang and Stone, Proposition 4.8.6), and this gives interval
holding. The diagonal case is
known, with n supports and no re-entry (Best and Hlouskova, Theorem 3.1, as restated by Xu,
Corollary 5.1).

Later work contains the same case. If every principal inverse of the covariance matrix sends the
all-ones vector to a positive vector, no asset returns and at most n supports occur, by the path
algorithm of Gómez, He and Pang (Theorem 18), which Pang and Han also use (Proposition 2.1). Their
parameter is nonnegative, and adding a constant to all returns, which changes no portfolio, brings
every breakpoint into that range. The condition holds for nonpositive blocks at every scaling and
for some type A blocks at special scalings, for example at constant positive correlation and equal variances. González-Sanz, Nutz and Riveros
Valdevenito (Theorem 3.2) characterize the stronger property that no asset ever enters the support.
Gupta, Mortagy and Pokutta (Theorem 9) treat identity covariance. Best and Zhang state in their
abstract that, for weakly correlated assets, exits are permanent and the number of parametric
intervals equals the number of assets.

These results do not give the type A test at every scaling, the necessity of the block test for
re-entry, or the exact maximum when some asset is not tied at minimum variance.

Several older papers were read only through abstracts, summaries or secondary accounts, as marked below. A
positive constant correlation gives a type A matrix, and so does a single-index covariance whose
loadings all have one sign. So an overlap of the sufficiency part with the constant correlation and
single index models of Elton, Gruber and Padberg (1978) has not been ruled out.

## Prior Work and Antecedents

- Richard W. Cottle, *Monotone solutions of the parametric linear complementarity problem*,
  Mathematical Programming 3 (1972), 210–224, doi:10.1007/BF01584990. Full text not read.
- Richard W. Cottle, Jong-Shi Pang and Richard E. Stone, *The Linear Complementarity Problem*,
  Section 4.8, doi:10.1137/1.9780898719000.
- Ikuyo Kaneko, *Isotone solutions of parametric linear complementarity problems*, Mathematical
  Programming 12 (1977), 48–59, doi:10.1007/BF01593768. Known only from a summary of its abstract.
- Nimrod Megiddo, *On monotonicity in parametric linear complementarity problems*, Mathematical
  Programming 12 (1977), 60–66, doi:10.1007/BF01593769. Restates two theorems of Cottle: for
  matrices with positive principal minors, solutions
  are monotone for every direction and every nonnegative intercept exactly when the off-diagonal
  entries are nonpositive. Read in full on December 25, 2026. The search log
  `sources/litsearch.md` is of December 23, so its row C6 and its list of unread texts still say
  that the full text was not read.
- Edwin J. Elton, Martin J. Gruber and Manfred W. Padberg, *Simple criteria for optimal portfolio
  selection: tracing out the efficient frontier*, The Journal of Finance 33(1) (1978), 296–302,
  doi:10.1111/j.1540-6261.1978.tb03407.x. Neither the text nor an abstract was read.
- Jong-Shi Pang, *A New and Efficient Algorithm for a Class of Portfolio Selection Problems*,
  Operations Research 28(3) (1980), 754–767, doi:10.1287/opre.28.3.754. Full text not read.
- Michael J. Best and Jaroslava Hlouskova, *The efficient frontier for bounded assets*, Mathematical
  Methods of Operations Research 52 (2000), 195–212, doi:10.1007/s001860000073. Full text not read.
  Theorem 3.1 is known from the restatement in Xu, Corollary 5.1.
- Haiyan Xu, *The Efficient Frontier for Partially Correlated, Bounded Assets*, essay, University of
  Waterloo, 2006, https://uwaterloo.ca/combinatorics-and-optimization/sites/default/files/uploads/documents/xu-h.pdf.
- Andrés Gómez, Ziyu He and Jong-Shi Pang, *Linear-step solvability of some folded concave and
  singly-parametric sparse optimization problems*, Mathematical Programming 198 (2023), 1339–1380,
  doi:10.1007/s10107-021-01766-4. Theorem 18 bounds the path by 2n steps when
  every principal inverse sends the restricted weights to a positive vector.
- Ziyu He, Shaoning Han, Andrés Gómez, Ying Cui and Jong-Shi Pang, *Comparing solution paths of
  sparse quadratic minimization with a Stieltjes matrix*, Mathematical Programming 204 (2024),
  517–566, doi:10.1007/s10107-023-01966-0. Proposition 3 bounds the number of pieces for matrices
  with nonpositive off-diagonal entries.
- Thomas Schmelzer, *The Efficient Frontier from a LASSO Solver*, arXiv:2609.37108. Reports re-entry
  numerically.
- Thomas Schmelzer and Trevor Hastie, *The Critical Line Algorithm and the Constrained LASSO: One
  Curve, Two Literatures*, arXiv:2609.25704.
- Thomas Schmelzer, *cvxcla: an operator-based critical line algorithm for the exact mean-variance
  frontier*, arXiv:2612.22982.
- Bernd Gärtner, Martin Jaggi and Clément Maria, *An Exponential Lower Bound on the Complexity of
  Regularization Paths*, arXiv:0903.4817.
- Julien Mairal and Bin Yu, *Complexity Analysis of the Lasso Regularization Path*, arXiv:1205.0079.
- Alec Kercheval and Ololade Sowunmi, *The Long-Only Minimum Variance Portfolio in a One-Factor
  Market: Theory and Asymptotics*, arXiv:2604.09986.
- Nick L. Gunther, Alec N. Kercheval and Ololade Sowunmi, *Understanding the Long-Only Minimum
  Variance Portfolio*, arXiv:2603.07692.

- Michael J. Best and Xili Zhang, *The Efficient Frontier for Weakly Correlated Assets*, Computational Economics 40 (2012), 355–375, doi:10.1007/s10614-011-9296-5. The abstract reports permanent exits for weakly correlated assets and as many parametric intervals as assets. The full text was not read.
- Jong-Shi Pang and Shaoning Han, *Some Strongly Polynomially Solvable Convex Quadratic Programs with Bounded Variables*, arXiv:2112.03886, Proposition 2.1.
- Alberto González-Sanz, Marcel Nutz and Andrés Riveros Valdevenito, *Monotonicity in Quadratically Regularized Linear Programs*, arXiv:2408.07871, Theorem 3.2.
- Swati Gupta, Hassan Mortagy and Sebastian Pokutta, *A Unifying Perspective on Descent Directions for Constrained Minimization and Switching Criteria*, arXiv:2006.08426, Theorem 9.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
