/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Which covariance blocks prevent portfolio re-entry?

An investor holds nonnegative weights `w` that sum to one and maximizes
`t μᵀw - wᵀQw / 2`, where `Q = D C D`. As the weight `t > 0` on expected return grows, an
asset can leave the optimal portfolio and later come back. Let `C` be a positive definite
rational matrix on at least two assets. The theorems below say exactly which of these matrices
exclude this for all positive rational scales `D` and all pairwise distinct rational returns
`μ`. For those matrices they give the largest number of sets of held assets that persist on an
open interval.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

/-! ## Covariance blocks -/

/-- The graph on assets that joins two different assets when their covariance entry is
nonzero. For a symmetric matrix `C`, assets `i ≠ j` are adjacent exactly when `C i j ≠ 0`. -/
def covGraph {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => C i j ≠ 0)

/-- The principal block `C_{KK}` on a set `K` of assets. -/
def block {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (K : Set (Fin n)) : Matrix K K ℚ :=
  C.submatrix Subtype.val Subtype.val

open scoped Classical in
/-- Type A: every entry of the block is nonnegative and every off-diagonal entry of the
inverse of the block is nonpositive. The inverse is that of the block itself, not a block of
the inverse of `C`. A single asset with positive variance has type A. The definition makes
sense for any set `K` of assets, connected or not. -/
def TypeA {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (K : Set (Fin n)) : Prop :=
  (∀ i j : K, 0 ≤ block C K i j) ∧ ∀ i j : K, i ≠ j → (block C K)⁻¹ i j ≤ 0

/-- Type B: the block has at least two assets and every off-diagonal entry is nonpositive. -/
def TypeB {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (K : Set (Fin n)) : Prop :=
  K.Nontrivial ∧ ∀ i j : K, i ≠ j → block C K i j ≤ 0

/-- `c_A`, the number of connected components of the covariance graph that have type A. -/
noncomputable def numTypeA {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  {K : (covGraph C).ConnectedComponent | TypeA C K.supp}.ncard

/-- `n_B`, the total number of assets that lie in connected components of type B. -/
noncomputable def numTypeBAssets {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  {i : Fin n | TypeB C ((covGraph C).connectedComponentMk i).supp}.ncard

/-! ## Portfolios without short sales -/

/-- The covariance matrix `Q = D C D`, where `D` is the diagonal matrix with entries `d`. -/
def scaledCov {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (d i : ℝ) * (C i j : ℝ) * (d j : ℝ)

/-- The mean-variance objective `t μᵀw - wᵀQw / 2` with `Q = D C D`. -/
noncomputable def objective {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (d mu : Fin n → ℚ)
    (t : ℝ) (w : Fin n → ℝ) : ℝ :=
  t * ∑ i, (mu i : ℝ) * w i - (1 / 2) * ∑ i, ∑ j, w i * scaledCov C d i j * w j

/-- `w` is a portfolio without short sales: every weight is nonnegative and the weights sum
to one. -/
def IsPortfolio {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- `w` is an optimal portfolio without short sales at the weight `t` on expected return: it
is a portfolio without short sales and maximizes the objective among all of them. -/
def IsOptimal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (d mu : Fin n → ℚ)
    (t : ℝ) (w : Fin n → ℝ) : Prop :=
  IsPortfolio w ∧ ∀ y : Fin n → ℝ, IsPortfolio y → objective C d mu t y ≤ objective C d mu t w

/-- `S` is the set `P(t)` of held assets at `t`, that is, the set of assets with strictly
positive weight in the optimal portfolio. For at least two assets, positive definite `C`,
positive `d` and `t ≥ 0`, the optimal portfolio exists and is unique
(`existsUnique_isOptimal`). -/
def IsHeldSet {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (d mu : Fin n → ℚ)
    (t : ℝ) (S : Finset (Fin n)) : Prop :=
  ∃ w, IsOptimal C d mu t w ∧ ∀ i, i ∈ S ↔ 0 < w i

/-- The sets of held assets that persist on some nonempty open interval of `(0, ∞)`. -/
def persistentHeldSets {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (d mu : Fin n → ℚ) :
    Set (Finset (Fin n)) :=
  {S | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ t ∈ Set.Ioo a b, IsHeldSet C d mu t S}

/-- `L(C, D, μ)`, the number of distinct sets of held assets that persist on some nonempty
open interval of `(0, ∞)`. There are finitely many sets of assets, so this is a true count. -/
noncomputable def heldSetCount {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ)
    (d mu : Fin n → ℚ) : ℕ :=
  (persistentHeldSets C d mu).ncard

/-- Asset `i` leaves and comes back: there are three nonempty open intervals of positive
parameters, in increasing order, with strictly positive weight on the first, zero weight on
the second and strictly positive weight on the third. -/
def ReEnters {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (d mu : Fin n → ℚ) (i : Fin n) : Prop :=
  ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ,
    0 < a₁ ∧ a₁ < b₁ ∧ b₁ ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ a₃ ∧ a₃ < b₃ ∧
    (∀ t ∈ Set.Ioo a₁ b₁, ∃ w, IsOptimal C d mu t w ∧ 0 < w i) ∧
    (∀ t ∈ Set.Ioo a₂ b₂, ∃ w, IsOptimal C d mu t w ∧ w i = 0) ∧
    (∀ t ∈ Set.Ioo a₃ b₃, ∃ w, IsOptimal C d mu t w ∧ 0 < w i)

/-- `T(C, D) = {i : (Qv)ᵢ = vᵀQv}`, where `v = w(0)` is the minimum-variance portfolio. At
`t = 0` the expected returns drop out of the objective, so they are set to zero here. -/
def tieSet {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) : Set (Fin n) :=
  {i | ∃ v, IsOptimal C d 0 0 v ∧
    (scaledCov C d).mulVec v i = v ⬝ᵥ (scaledCov C d).mulVec v}

/-! ## The family with no failing proper block, and the two explicit instances -/

/-- The number `f_k = k / (2 (k + 1))`. -/
def blockThreshold (k : ℕ) : ℚ := (k : ℚ) / (2 * ((k : ℚ) + 1))

/-- The matrix of size `m + 2` with diagonal `1` and all off-diagonal entries `1/2`, except
that the two entries for the first two assets are `(f_{m-1} + f_m) / 2`. It is used only for
`m ≥ 1`, where `m - 1` is the ordinary difference. -/
def hiddenBlockCov (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
      (blockThreshold (m - 1) + blockThreshold m) / 2
    else 1 / 2

/-- The covariance matrix `C` of the three-asset instance. -/
def threeAssetCov : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 1 / 2, -1 / 4; 1 / 2, 1, 0; -1 / 4, 0, 1]

/-- The diagonal of `D` in the three-asset instance. -/
def threeAssetScale : Fin 3 → ℚ := ![5 / 2, 1, 1]

/-- The expected returns `μ` of the three-asset instance. -/
def threeAssetReturn : Fin 3 → ℚ := ![49 / 40, 1, 0]

/-- The covariance matrix `C` of the four-asset instance. -/
def fourAssetCov : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 1 / 4, 2 / 5, 2 / 5; 1 / 4, 1, 2 / 5, 2 / 5;
    2 / 5, 2 / 5, 1, 1 / 4; 2 / 5, 2 / 5, 1 / 4, 1]

/-- The diagonal of `D` in the four-asset instance. -/
def fourAssetScale : Fin 4 → ℚ := ![1000 / 639, 1 / 2, 1, 1]

/-- The expected returns `μ = D (119999/100000, 119999/100000, 3/2, 9/4)ᵀ` of the four-asset
instance. -/
def fourAssetReturn : Fin 4 → ℚ :=
  ![1000 / 639 * (119999 / 100000), 1 / 2 * (119999 / 100000), 3 / 2, 9 / 4]

/-! ## Compared theorems

Throughout, `C` is a rational matrix whose real form is positive definite (this includes
symmetry), `d` is the diagonal of `D`, and there are at least two assets. Assets are numbered
from `0`, so asset `k` of the text is `k - 1` here. -/

/-- For a positive definite rational matrix `C` on at least two assets, positive rational scales,
any rational returns and every real `t ≥ 0`, there is exactly one optimal portfolio without
short sales. The returns need not be distinct here. -/
theorem existsUnique_isOptimal {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) (d mu : Fin n → ℚ) (hd : ∀ i, 0 < d i)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃! w : Fin n → ℝ, IsOptimal C d mu t w := by
  sorry

/-- **Classification.** For a positive definite rational matrix `C` on at least two assets,
the following are equivalent. For all positive rational scales, all pairwise distinct rational
returns and every asset, the set of `t > 0` at which the asset has positive weight is an
interval, possibly empty. Every connected component of the covariance graph has type A or
type B. -/
theorem no_reentry_iff_blocks {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) :
    (∀ d mu : Fin n → ℚ, (∀ i, 0 < d i) → Function.Injective mu →
      ∀ w : ℝ → Fin n → ℝ, (∀ t, 0 < t → IsOptimal C d mu t (w t)) →
        ∀ i, Set.OrdConnected {t : ℝ | 0 < t ∧ 0 < w t i}) ↔
    ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp := by
  sorry

/-- For a positive definite rational matrix `C` on at least two assets, if some connected
component has neither type A nor type B, then for some positive rational scales and pairwise
distinct rational returns some asset has positive weight on two open intervals of positive
parameters that are separated by an open interval on which its weight is zero. -/
theorem exists_reentry_of_not_blocks {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef)
    (hK : ¬ ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp) :
    ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧
      ∃ i, ReEnters C d mu i := by
  sorry

/-- **Exact maximum for fixed `C`.** For a positive definite rational matrix `C` on at least
two assets whose components all have type A or type B, the largest number of distinct sets of
held assets that persist on an open interval, over all positive rational scales and pairwise
distinct rational returns, is `2n - c_A - n_B`. The maximum is attained. Here
`c_A + n_B ≤ n`, so the subtraction of natural numbers is the ordinary one. -/
theorem isGreatest_heldSetCount {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef)
    (hK : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp) :
    IsGreatest {L : ℕ | ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧
      L = heldSetCount C d mu} (2 * n - numTypeA C - numTypeBAssets C) := by
  sorry

/-- **Exact maximum for fixed `C` and `D`.** For a positive definite rational matrix `C` on at
least two assets whose components all have type A or type B, and any fixed positive rational
scales, the largest number of distinct sets of held assets that persist on an open interval,
over all pairwise distinct rational returns, is `2n - |T(C, D)|`. The maximum is attained.
Here `|T(C, D)| ≤ n`, so the subtraction of natural numbers is the ordinary one. -/
theorem isGreatest_heldSetCount_fixed_scale {n : ℕ} (hn : 2 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℚ) (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef)
    (hK : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
    (d : Fin n → ℚ) (hd : ∀ i, 0 < d i) :
    IsGreatest {L : ℕ | ∃ mu : Fin n → ℚ, Function.Injective mu ∧ L = heldSetCount C d mu}
      (2 * n - (tieSet C d).ncard) := by
  sorry

/-- For positive definite `C` on at least two assets and positive rational scales, let `v` be
the minimum-variance portfolio. An asset lies in `T(C, D)` exactly when its marginal variance
equals that of every held asset. So `T(C, D)` contains every held asset, and it contains a
zero-weight asset exactly when that asset is tied with the held ones. -/
theorem mem_tieSet_iff {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) (d : Fin n → ℚ) (hd : ∀ i, 0 < d i)
    (v : Fin n → ℝ) (hv : IsOptimal C d 0 0 v) :
    (∀ i, 0 < v i → i ∈ tieSet C d) ∧
    ∀ i, i ∈ tieSet C d ↔
      ∀ j, 0 < v j → (scaledCov C d).mulVec v i = (scaledCov C d).mulVec v j := by
  sorry

/-- For a positive definite rational matrix `C` on at least two assets whose components all
have type A or type B, the sets `T(C, D)` that occur for positive rational scales are exactly
the sets that contain every asset of every type B component and at least one asset of every
type A component. -/
theorem exists_tieSet_eq_iff {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef)
    (hK : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
    (U : Set (Fin n)) :
    (∃ d : Fin n → ℚ, (∀ i, 0 < d i) ∧ tieSet C d = U) ↔
      (∀ K : (covGraph C).ConnectedComponent, TypeB C K.supp → K.supp ⊆ U) ∧
      ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp → (K.supp ∩ U).Nonempty := by
  sorry

/-- For every `m ≥ 1` the matrix `hiddenBlockCov m`, of size `m + 2`, is positive definite and
every nonempty proper principal block of it has type A. Still, for some positive rational
scales and pairwise distinct rational returns, some asset leaves and comes back. -/
theorem hiddenBlockCov_reentry (m : ℕ) (hm : 1 ≤ m) :
    ((hiddenBlockCov m).map (fun q : ℚ => (q : ℝ))).PosDef ∧
    (∀ S : Set (Fin (m + 2)), S.Nonempty → S ≠ Set.univ → TypeA (hiddenBlockCov m) S) ∧
    ∃ d mu : Fin (m + 2) → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧
      ∃ i, ReEnters (hiddenBlockCov m) d mu i := by
  sorry

/-- Type A for all principal blocks of a bounded size does not exclude re-entry. For every
bound `k` there is a positive definite rational matrix on at least two assets such that every
nonempty principal block on at most `k` assets has type A, and yet some asset leaves and comes
back for some positive rational scales and pairwise distinct rational returns. -/
theorem no_bounded_block_test (k : ℕ) :
    ∃ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℚ), 2 ≤ n ∧
      (C.map (fun q : ℚ => (q : ℝ))).PosDef ∧
      (∀ S : Set (Fin n), S.Nonempty → S.ncard ≤ k → TypeA C S) ∧
      ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧
        ∃ i, ReEnters C d mu i := by
  sorry

/-- **Three-asset instance.** The matrix is positive definite, the scales are positive, the
returns are pairwise distinct, and some component has neither type. On the open intervals cut
out of `(0, ∞)` by `15/17, 1, 10/9, 200/9`, the sets of held assets are, in order,
`{1,2,3}, {2,3}, {2}, {1,2}, {1}` in the numbering of the text. So the first asset leaves and
comes back. -/
theorem threeAsset_reentry :
    (threeAssetCov.map (fun q : ℚ => (q : ℝ))).PosDef ∧
    (∀ i, 0 < threeAssetScale i) ∧ Function.Injective threeAssetReturn ∧
    (¬ ∀ K : (covGraph threeAssetCov).ConnectedComponent,
      TypeA threeAssetCov K.supp ∨ TypeB threeAssetCov K.supp) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) (15 / 17),
      IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {0, 1, 2}) ∧
    (∀ t ∈ Set.Ioo (15 / 17 : ℝ) 1,
      IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {1, 2}) ∧
    (∀ t ∈ Set.Ioo (1 : ℝ) (10 / 9),
      IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {1}) ∧
    (∀ t ∈ Set.Ioo (10 / 9 : ℝ) (200 / 9),
      IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {0, 1}) ∧
    (∀ t ∈ Set.Ioi (200 / 9 : ℝ),
      IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {0}) ∧
    ReEnters threeAssetCov threeAssetScale threeAssetReturn 0 := by
  sorry

/-- **Four-asset instance.** The matrix is positive definite, the scales are positive and the
returns are pairwise distinct. Every principal block on three assets has type A, the assets
form a single component, and the full block has neither type. The sets of held assets are
`{1,2,3,4}`, `{3,4}` and `{1,3,4}`, in the numbering of the text, throughout neighborhoods of
the three increasing parameters `615000000/2096287211`, `1/3` and `24800000/70431997`. So the
first asset leaves and comes back. -/
theorem fourAsset_reentry :
    (fourAssetCov.map (fun q : ℚ => (q : ℝ))).PosDef ∧
    (∀ i, 0 < fourAssetScale i) ∧ Function.Injective fourAssetReturn ∧
    (∀ S : Set (Fin 4), S.ncard = 3 → TypeA fourAssetCov S) ∧
    (covGraph fourAssetCov).Connected ∧
    ¬ TypeA fourAssetCov Set.univ ∧ ¬ TypeB fourAssetCov Set.univ ∧
    (615000000 / 2096287211 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 24800000 / 70431997 ∧
    (∀ᶠ t in nhds (615000000 / 2096287211 : ℝ),
      IsHeldSet fourAssetCov fourAssetScale fourAssetReturn t {0, 1, 2, 3}) ∧
    (∀ᶠ t in nhds (1 / 3 : ℝ),
      IsHeldSet fourAssetCov fourAssetScale fourAssetReturn t {2, 3}) ∧
    (∀ᶠ t in nhds (24800000 / 70431997 : ℝ),
      IsHeldSet fourAssetCov fourAssetScale fourAssetReturn t {0, 2, 3}) ∧
    ReEnters fourAssetCov fourAssetScale fourAssetReturn 0 := by
  sorry

end CovarianceBlocksPortfolioReentry
