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
# Re-entry in portfolios without short sales: definitions

An investor holds nonnegative weights `w` that sum to one and maximizes
`t μᵀw - wᵀQw / 2`, where `Q = D C D`. As the weight `t > 0` on expected return grows, an
asset can leave the optimal portfolio and later come back. This file defines the covariance
blocks, the optimal portfolios and the counts used in the theorems.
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

end CovarianceBlocksPortfolioReentry
