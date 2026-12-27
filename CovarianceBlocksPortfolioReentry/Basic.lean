/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Optimality conditions, existence and uniqueness

For a positive definite rational matrix `C` on at least one asset, positive rational scales and
rational returns, the first-order conditions are sufficient for optimality, and the optimal
portfolio exists and is unique. The second part collects simple facts about blocks and about the
block types of the whole set of assets.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix

variable {n : ℕ}

/-- The objective in terms of dot products. -/
theorem objective_eq (C : Matrix (Fin n) (Fin n) ℚ) (d mu : Fin n → ℚ) (t : ℝ)
    (w : Fin n → ℝ) :
    objective C d mu t w =
      t * ((fun i => (mu i : ℝ)) ⬝ᵥ w) - 1 / 2 * (w ⬝ᵥ (scaledCov C d) *ᵥ w) := by
  simp only [objective, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The scaled covariance matrix is positive definite. -/
theorem scaledCov_posDef {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) {d : Fin n → ℚ} (hd : ∀ i, 0 < d i) :
    (scaledCov C d).PosDef := by
  have h : scaledCov C d = (Matrix.diagonal fun i => (d i : ℝ))ᴴ *
      C.map (fun q : ℚ => (q : ℝ)) * Matrix.diagonal (fun i => (d i : ℝ)) := by
    ext i j
    simp [scaledCov, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [h]
  refine hC.conjTranspose_mul_mul_same fun x y hxy => ?_
  funext i
  have hi := congrFun hxy i
  simp only [Matrix.mulVec_diagonal] at hi
  exact mul_left_cancel₀ (by exact_mod_cast (hd i).ne') hi

/-- The scaled covariance matrix is symmetric. -/
theorem scaledCov_symm {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) (d : Fin n → ℚ) :
    (scaledCov C d)ᵀ = scaledCov C d := by
  ext i j
  have h := hC.isHermitian.apply i j
  simp only [Matrix.map_apply, star_trivial] at h
  simp only [Matrix.transpose_apply, scaledCov, Matrix.of_apply, h]
  ring

/-- The quadratic form of the scaled covariance matrix is nonnegative. -/
theorem scaledCov_nonneg {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) {d : Fin n → ℚ} (hd : ∀ i, 0 < d i)
    (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (scaledCov C d) *ᵥ x := by
  simpa using (scaledCov_posDef hC hd).posSemidef.dotProduct_mulVec_nonneg x

/-- The bilinear form of the scaled covariance matrix is symmetric. -/
theorem scaledCov_comm {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) (d : Fin n → ℚ) (x y : Fin n → ℝ) :
    x ⬝ᵥ (scaledCov C d) *ᵥ y = y ⬝ᵥ (scaledCov C d) *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, scaledCov_symm hC, dotProduct_comm]

/-- The first-order conditions with a multiplier `u` for the budget are sufficient. -/
theorem isOptimal_of_kkt {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) {d : Fin n → ℚ} (hd : ∀ i, 0 < d i)
    (mu : Fin n → ℚ) (t : ℝ) (w : Fin n → ℝ) (u : ℝ) (hw : IsPortfolio w)
    (hg : ∀ i, 0 ≤ ((scaledCov C d) *ᵥ w) i - t * mu i - u)
    (hs : ∀ i, w i * (((scaledCov C d) *ᵥ w) i - t * mu i - u) = 0) :
    IsOptimal C d mu t w := by
  refine ⟨hw, fun y hy => ?_⟩
  have hq := scaledCov_nonneg hC hd (y - w)
  have hcomm := scaledCov_comm hC d y w
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct] at hq
  have h1 : 0 ≤ ∑ i, y i * (((scaledCov C d) *ᵥ w) i - t * mu i - u) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hy.1 i) (hg i)
  have h2 : ∑ i, w i * (((scaledCov C d) *ᵥ w) i - t * mu i - u) = 0 :=
    Finset.sum_eq_zero fun i _ => hs i
  have key : ∀ z : Fin n → ℝ, IsPortfolio z →
      ∑ i, z i * (((scaledCov C d) *ᵥ w) i - t * mu i - u) =
        z ⬝ᵥ (scaledCov C d) *ᵥ w - t * ((fun i => (mu i : ℝ)) ⬝ᵥ z) - u := by
    intro z hz
    have : ∀ i, z i * (((scaledCov C d) *ᵥ w) i - t * mu i - u) =
        z i * ((scaledCov C d) *ᵥ w) i - t * (mu i * z i) - u * z i := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hz.2, mul_one, dotProduct]
  rw [key y hy] at h1
  rw [key w hw] at h2
  rw [objective_eq, objective_eq]
  linarith

/-- Two optimal portfolios coincide. -/
theorem isOptimal_unique {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) {d : Fin n → ℚ} (hd : ∀ i, 0 < d i)
    {mu : Fin n → ℚ} {t : ℝ} {w z : Fin n → ℝ} (hw : IsOptimal C d mu t w)
    (hz : IsOptimal C d mu t z) : w = z := by
  by_contra hne
  have hpos : 0 < (w - z) ⬝ᵥ (scaledCov C d) *ᵥ (w - z) := by
    simpa using (scaledCov_posDef hC hd).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hcomm := scaledCov_comm hC d z w
  have hm : IsPortfolio ((1 / 2 : ℝ) • (w + z)) := by
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hw.1.1 i
      have h2 := hz.1.1 i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linarith
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, hw.1.2, hz.1.2]
      norm_num
  have h1 := hw.2 _ hm
  have h2 := hz.2 _ hm
  rw [objective_eq, objective_eq] at h1 h2
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct] at hpos
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, dotProduct_smul, smul_dotProduct,
    dotProduct_add, add_dotProduct, smul_eq_mul] at h1 h2
  linarith

/-- The set of portfolios is compact. -/
theorem isCompact_portfolios : IsCompact {w : Fin n → ℝ | IsPortfolio w} := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)) ?_ ?_
  · have h : {w : Fin n → ℝ | IsPortfolio w} =
        (⋂ i, {w : Fin n → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w
      simp [IsPortfolio]
    rw [h]
    refine IsClosed.inter (isClosed_iInter fun i => ?_) ?_
    · exact isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · intro w hw
    refine ⟨fun i => hw.1 i, fun i => ?_⟩
    calc w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2

/-- An optimal portfolio exists as soon as there is an asset. -/
theorem exists_isOptimal (hn : 0 < n) (C : Matrix (Fin n) (Fin n) ℚ) (d mu : Fin n → ℚ)
    (t : ℝ) : ∃ w : Fin n → ℝ, IsOptimal C d mu t w := by
  have hne : {w : Fin n → ℝ | IsPortfolio w}.Nonempty := by
    refine ⟨Pi.single ⟨0, hn⟩ 1, fun i => ?_, ?_⟩
    · by_cases h : i = ⟨0, hn⟩
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
  have hcont : Continuous (objective C d mu t) := by
    unfold objective
    fun_prop
  obtain ⟨w, hw, hmax⟩ := isCompact_portfolios.exists_isMaxOn hne hcont.continuousOn
  exact ⟨w, hw, fun y hy => hmax hy⟩

/-- For a positive definite rational matrix `C` on at least two assets, positive rational scales,
any rational returns and every real `t ≥ 0`, there is exactly one optimal portfolio without
short sales. The returns need not be distinct here. -/
theorem existsUnique_isOptimal {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) (d mu : Fin n → ℚ) (hd : ∀ i, 0 < d i)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃! w : Fin n → ℝ, IsOptimal C d mu t w := by
  have _ := ht
  obtain ⟨w, hw⟩ := exists_isOptimal (by lia) C d mu t
  exact ⟨w, hw, fun z hz => isOptimal_unique hC hd hz hw⟩

/-- The set of held assets at a given parameter is unique. -/
theorem isHeldSet_unique {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) {d : Fin n → ℚ} (hd : ∀ i, 0 < d i)
    {mu : Fin n → ℚ} {t : ℝ} {S S' : Finset (Fin n)} (h : IsHeldSet C d mu t S)
    (h' : IsHeldSet C d mu t S') : S = S' := by
  obtain ⟨w, hw, hS⟩ := h
  obtain ⟨z, hz, hS'⟩ := h'
  obtain rfl := isOptimal_unique hC hd hw hz
  ext i
  rw [hS, hS']

/-- Type A can be read off from any matrix that inverts the block. -/
theorem typeA_iff_of_mul_eq_one {C : Matrix (Fin n) (Fin n) ℚ} {K : Set (Fin n)}
    [i₁ : Fintype K] [i₂ : DecidableEq K] {B : Matrix K K ℚ} (h : block C K * B = 1) :
    TypeA C K ↔ (∀ i j : K, 0 ≤ C i j) ∧ ∀ i j : K, i ≠ j → B i j ≤ 0 := by
  have e : ∀ (j₁ : Fintype K) (j₂ : DecidableEq K),
      @Inv.inv _ (@Matrix.inv _ _ j₁ j₂ _) (block C K) = B := by
    intro j₁ j₂
    obtain rfl := Subsingleton.elim i₁ j₁
    obtain rfl := Subsingleton.elim i₂ j₂
    exact Matrix.inv_eq_right_inv h
  unfold TypeA
  rw [e]
  rfl

/-- Type A for the set of all assets, read off from an inverse of the whole matrix. -/
theorem typeA_univ_iff_of_mul_eq_one {C N : Matrix (Fin n) (Fin n) ℚ} (h : C * N = 1) :
    TypeA C Set.univ ↔ (∀ i j, 0 ≤ C i j) ∧ ∀ i j, i ≠ j → N i j ≤ 0 := by
  classical
  have hb : block C Set.univ * block N Set.univ = 1 := by
    have h2 : block C Set.univ * block N Set.univ = block (C * N) Set.univ :=
      Matrix.submatrix_mul_equiv C N _ (Equiv.Set.univ (Fin n)) _
    rw [h2, h]
    exact Matrix.submatrix_one _ Subtype.val_injective
  rw [typeA_iff_of_mul_eq_one hb]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => h1 ⟨i, trivial⟩ ⟨j, trivial⟩, fun i j hij =>
      h2 ⟨i, trivial⟩ ⟨j, trivial⟩ fun e => hij (congrArg Subtype.val e)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => h1 i j, fun i j hij => h2 i j fun e => hij (Subtype.ext e)⟩

/-- Every set of assets has type A for the identity matrix. -/
theorem typeA_one (K : Set (Fin n)) : TypeA (1 : Matrix (Fin n) (Fin n) ℚ) K := by
  classical
  have h : block (1 : Matrix (Fin n) (Fin n) ℚ) K = 1 :=
    Matrix.submatrix_one _ Subtype.val_injective
  refine (typeA_iff_of_mul_eq_one (B := 1) (by rw [h, one_mul])).2
    ⟨fun i j => ?_, fun i j hij => (Matrix.one_apply_ne hij).le⟩
  rw [Matrix.one_apply]
  split_ifs <;> norm_num

/-- A connected covariance graph has a single component, which contains every asset. -/
theorem supp_eq_univ_of_connected {C : Matrix (Fin n) (Fin n) ℚ} (h : (covGraph C).Connected)
    (K : (covGraph C).ConnectedComponent) : K.supp = Set.univ := by
  induction K using SimpleGraph.ConnectedComponent.ind with
  | _ v =>
    ext w
    simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using h.preconnected w v

/-- A nonzero real vector has a positive sum of squares. -/
theorem sum_sq_pos {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩

/-- An asset in the set of held assets has positive weight. -/
theorem IsHeldSet.exists_pos {C : Matrix (Fin n) (Fin n) ℚ} {d mu : Fin n → ℚ} {t : ℝ}
    {S : Finset (Fin n)} (h : IsHeldSet C d mu t S) {i : Fin n} (hi : i ∈ S) :
    ∃ w, IsOptimal C d mu t w ∧ 0 < w i := by
  obtain ⟨w, hw, hS⟩ := h
  exact ⟨w, hw, (hS i).1 hi⟩

/-- An asset outside the set of held assets has zero weight. -/
theorem IsHeldSet.exists_eq_zero {C : Matrix (Fin n) (Fin n) ℚ} {d mu : Fin n → ℚ} {t : ℝ}
    {S : Finset (Fin n)} (h : IsHeldSet C d mu t S) {i : Fin n} (hi : i ∉ S) :
    ∃ w, IsOptimal C d mu t w ∧ w i = 0 := by
  obtain ⟨w, hw, hS⟩ := h
  exact ⟨w, hw, le_antisymm (not_lt.mp fun hp => hi ((hS i).2 hp)) (hw.1.1 i)⟩

/-- The identity matrix is positive definite over the reals. -/
theorem one_map_posDef : ((1 : Matrix (Fin n) (Fin n) ℚ).map (fun q : ℚ => (q : ℝ))).PosDef := by
  rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one]
  exact Matrix.PosDef.one

end CovarianceBlocksPortfolioReentry
