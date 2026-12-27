/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-!
# The problem without the budget constraint

For a real positive definite matrix `A` and a vector `q`, `IsSol A q x` states the first-order
conditions of minimizing `xᵀAx / 2 - qᵀx` over nonnegative `x`. This file proves comparison
and stability facts about these solutions that do not use inverses of principal blocks.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix Filter Topology

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- The first-order conditions of minimizing `xᵀAx / 2 - qᵀx` over nonnegative `x`. -/
def IsSol (A : Matrix (Fin n) (Fin n) ℝ) (q x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, q i ≤ (A *ᵥ x) i) ∧ ∀ i, x i * ((A *ᵥ x) i - q i) = 0

/-- A solution whose set of positive coordinates is `S`, with a strictly positive gap at every
coordinate outside `S`. -/
def IsStrictSol (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (S : Finset (Fin n))
    (x : Fin n → ℝ) : Prop :=
  (∀ k ∈ S, 0 < x k) ∧ (∀ k, k ∉ S → x k = 0) ∧ (∀ k ∈ S, (A *ᵥ x) k = q k) ∧
    ∀ k, k ∉ S → q k < (A *ᵥ x) k

/-- A strict solution satisfies the first-order conditions. -/
theorem IsStrictSol.isSol {q x : Fin n → ℝ} {S : Finset (Fin n)} (h : IsStrictSol A q S x) :
    IsSol A q x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · by_cases hi : i ∈ S
    · exact (h1 i hi).le
    · exact (h2 i hi).ge
  · by_cases hi : i ∈ S
    · exact (h3 i hi).ge
    · exact (h4 i hi).le
  · by_cases hi : i ∈ S
    · rw [h3 i hi, sub_self, mul_zero]
    · rw [h2 i hi, zero_mul]

/-- A real positive definite matrix is symmetric. -/
theorem posDef_symm (hA : A.PosDef) (i j : Fin n) : A i j = A j i := by
  simpa using hA.isHermitian.apply j i

/-- The bilinear form of a positive definite matrix is symmetric. -/
theorem bilin_comm (hA : A.PosDef) (x y : Fin n → ℝ) :
    ∑ i, x i * (A *ᵥ y) i = ∑ i, y i * (A *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [posDef_symm hA j i]
  ring

/-- The quadratic form of a positive definite matrix is nonnegative. -/
theorem quad_nonneg (hA : A.PosDef) (x : Fin n → ℝ) : 0 ≤ ∑ i, x i * (A *ᵥ x) i := by
  simpa [dotProduct] using hA.posSemidef.dotProduct_mulVec_nonneg x

/-- A vector on which the quadratic form is nonpositive is zero. -/
theorem eq_zero_of_quad (hA : A.PosDef) {x : Fin n → ℝ}
    (h : ∑ i, x i * (A *ᵥ x) i ≤ 0) : x = 0 := by
  by_contra hx
  have := hA.dotProduct_mulVec_pos hx
  simp only [dotProduct, star_trivial] at this
  linarith

/-- The diagonal entries are positive. -/
theorem diag_pos' (hA : A.PosDef) (i : Fin n) : 0 < A i i := hA.diag_pos

/-- A coordinate is bounded by the quadratic form. -/
theorem exists_coord_bound (hA : A.PosDef) (i : Fin n) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, x i ^ 2 ≤ c * ∑ k, x k * (A *ᵥ x) k := by
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, A *ᵥ v = Pi.single i 1 := by
    refine ⟨A⁻¹ *ᵥ Pi.single i 1, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      hA.isUnit), Matrix.one_mulVec]
  have hvi : ∑ k, v k * (A *ᵥ v) k = v i := by
    rw [hv]
    simp [Pi.single_apply]
  have hpos : 0 < v i := by
    rcases lt_or_ge 0 (v i) with h | h
    · exact h
    · have h0 := eq_zero_of_quad hA (hvi.trans_le h)
      rw [h0, Matrix.mulVec_zero] at hv
      have := congrFun hv i
      simp at this
  refine ⟨v i, hpos, fun x => ?_⟩
  have hx : ∑ k, x k * (A *ᵥ v) k = x i := by
    rw [hv]
    simp [Pi.single_apply]
  have hc := bilin_comm hA x v
  have hq := quad_nonneg hA (x - (x i / v i) • v)
  have e : ∑ k, (x - (x i / v i) • v) k * (A *ᵥ (x - (x i / v i) • v)) k =
      ∑ k, x k * (A *ᵥ x) k - (x i / v i) * ∑ k, x k * (A *ᵥ v) k -
        (x i / v i) * ∑ k, v k * (A *ᵥ x) k +
        (x i / v i) ^ 2 * ∑ k, v k * (A *ᵥ v) k := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, ← hc, hx, hvi] at hq
  have h2 : (x i / v i) ^ 2 * v i = x i ^ 2 / v i := by
    field_simp
  have h3 : x i / v i * x i = x i ^ 2 / v i := by
    ring
  rw [h2, h3] at hq
  have h4 : x i ^ 2 / v i ≤ ∑ k, x k * (A *ᵥ x) k := by linarith
  rw [div_le_iff₀ hpos] at h4
  linarith

/-- The comparison principle for a positive definite matrix whose rows in `K` have nonpositive
off-diagonal entries and vanish outside `K`. -/
theorem nonpos_of_zmatrix (hA : A.PosDef) {K : Set (Fin n)}
    (hneg : ∀ i ∈ K, ∀ j, j ≠ i → A i j ≤ 0) (hout : ∀ i ∈ K, ∀ j, j ∉ K → A i j = 0)
    {δ : Fin n → ℝ} (h : ∀ i ∈ K, 0 < δ i → (A *ᵥ δ) i ≤ 0) : ∀ i ∈ K, δ i ≤ 0 := by
  classical
  set z : Fin n → ℝ := fun i => if i ∈ K then max (δ i) 0 else 0 with hz
  have hz0 : z = 0 := by
    refine eq_zero_of_quad hA (Finset.sum_nonpos fun i _ => ?_)
    by_cases hi : i ∈ K
    · rcases le_or_gt (δ i) 0 with hd | hd
      · have : z i = 0 := by simp [hz, hi, hd]
        rw [this, zero_mul]
      · have hzi : z i = δ i := by simp [hz, hi, hd.le]
        rw [hzi]
        refine mul_nonpos_of_nonneg_of_nonpos hd.le (le_trans ?_ (h i hi hd))
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hji : j = i
        · rw [hji, hzi]
        · by_cases hj : j ∈ K
          · refine mul_le_mul_of_nonpos_left ?_ (hneg i hi j hji)
            simp [hz, hj]
          · rw [hout i hi j hj, zero_mul, zero_mul]
    · have : z i = 0 := by simp [hz, hi]
      rw [this, zero_mul]
  intro i hi
  have := congrFun hz0 i
  simp only [hz, hi, ite_true, Pi.zero_apply] at this
  exact (le_max_left _ _).trans this.le

/-- If the rows in `K` vanish outside `K`, then so do the rows in `K` of the inverse. -/
theorem inverse_zero_off (hA : A.PosDef) {K : Set (Fin n)}
    (hout : ∀ i ∈ K, ∀ j, j ∉ K → A i j = 0) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : A * R = 1) : ∀ i ∈ K, ∀ j, j ∉ K → R i j = 0 := by
  classical
  intro i hi j hj
  set z : Fin n → ℝ := fun k => if k ∈ K then R k j else 0 with hz
  have hz0 : z = 0 := by
    refine eq_zero_of_quad hA (Finset.sum_nonpos fun k _ => ?_)
    by_cases hk : k ∈ K
    · have h1 : (A *ᵥ z) k = (A * R) k j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ K
        · simp [hz, hl]
        · rw [hout k hk l hl, zero_mul, zero_mul]
      rw [h1, hR, Matrix.one_apply_ne (fun e : k = j => hj (e ▸ hk)), mul_zero]
    · simp [hz, hk]
  have := congrFun hz0 i
  simpa [hz, hi] using this

/-- The first-order conditions on a set `K` determine the solution on `K`, when the rows in
`K` vanish outside `K`. -/
theorem sol_unique_on (hA : A.PosDef) {K : Set (Fin n)}
    (hout : ∀ i ∈ K, ∀ j, j ∉ K → A i j = 0) {q x y : Fin n → ℝ}
    (hx : ∀ i ∈ K, 0 ≤ x i ∧ q i ≤ (A *ᵥ x) i ∧ x i * ((A *ᵥ x) i - q i) = 0)
    (hy : ∀ i ∈ K, 0 ≤ y i ∧ q i ≤ (A *ᵥ y) i ∧ y i * ((A *ᵥ y) i - q i) = 0) :
    ∀ i ∈ K, x i = y i := by
  classical
  set z : Fin n → ℝ := fun k => if k ∈ K then x k - y k else 0 with hz
  have hz0 : z = 0 := by
    refine eq_zero_of_quad hA (Finset.sum_nonpos fun k _ => ?_)
    by_cases hk : k ∈ K
    · have h1 : (A *ᵥ z) k = (A *ᵥ x) k - (A *ᵥ y) k := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ K
        · simp [hz, hl, mul_sub]
        · rw [hout k hk l hl]
          ring
      have hzk : z k = x k - y k := by simp [hz, hk]
      obtain ⟨a1, a2, a3⟩ := hx k hk
      obtain ⟨b1, b2, b3⟩ := hy k hk
      rw [h1, hzk]
      nlinarith [mul_nonneg a1 (sub_nonneg.2 b2), mul_nonneg b1 (sub_nonneg.2 a2)]
    · simp [hz, hk]
  intro i hi
  have := congrFun hz0 i
  simp only [hz, hi, ite_true, Pi.zero_apply] at this
  linarith

/-- Solutions are unique. -/
theorem IsSol.unique (hA : A.PosDef) {q x y : Fin n → ℝ} (hx : IsSol A q x)
    (hy : IsSol A q y) : x = y := by
  funext i
  exact sol_unique_on hA (K := Set.univ) (fun _ _ j hj => absurd trivial hj)
    (fun i _ => ⟨hx.1 i, hx.2.1 i, hx.2.2 i⟩) (fun i _ => ⟨hy.1 i, hy.2.1 i, hy.2.2 i⟩) i trivial

/-- The change of the solution pairs nonnegatively with the change of the data. -/
theorem IsSol.mono_pairing (hA : A.PosDef) {q q' x x' : Fin n → ℝ} (hx : IsSol A q x)
    (hx' : IsSol A q' x') : 0 ≤ ∑ i, (q' i - q i) * (x' i - x i) := by
  refine (quad_nonneg hA (x' - x)).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Matrix.mulVec_sub]
  simp only [Pi.sub_apply]
  nlinarith [mul_nonneg (hx.1 i) (sub_nonneg.2 (hx'.2.1 i)),
    mul_nonneg (hx'.1 i) (sub_nonneg.2 (hx.2.1 i)), hx.2.2 i, hx'.2.2 i]

/-- The equations on a set `S` of coordinates have a solution that vanishes outside `S` and
depends linearly on the right-hand side. -/
theorem exists_solve (hA : A.PosDef) (S : Finset (Fin n)) :
    ∃ G : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ q, (∀ k, k ∉ S → G q k = 0) ∧
      ∀ k ∈ S, (A *ᵥ G q) k = q k := by
  classical
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun k =>
    if k ∈ S then (LinearMap.proj k).comp (Matrix.mulVecLin A) else LinearMap.proj k
  have hL1 : ∀ x, ∀ k ∈ S, L x k = (A *ᵥ x) k := fun x k hk => by simp [L, hk]
  have hL2 : ∀ x, ∀ k, k ∉ S → L x k = x k := fun x k hk => by simp [L, hk]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine eq_zero_of_quad hA (Finset.sum_nonpos fun k _ => ?_)
    by_cases hk : k ∈ S
    · rw [← hL1 x k hk, hx]
      simp
    · rw [← hL2 x k hk, hx]
      simp
  let P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun k =>
    if k ∈ S then LinearMap.proj k else 0
  let e := LinearEquiv.ofInjectiveEndo L hinj
  refine ⟨e.symm.toLinearMap.comp P, fun q => ?_⟩
  have h : L (e.symm (P q)) = P q := e.apply_symm_apply (P q)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have := congrFun h k
    rw [hL2 _ k hk] at this
    simpa [P, hk] using this
  · have := congrFun h k
    rw [hL1 _ k hk] at this
    simpa [P, hk] using this

/-- Strict solutions persist under small changes of the data. -/
theorem IsStrictSol.eventually (hA : A.PosDef) {q x : Fin n → ℝ} {S : Finset (Fin n)}
    (h : IsStrictSol A q S x) : ∀ᶠ q' in 𝓝 q, ∃ x', IsStrictSol A q' S x' := by
  obtain ⟨G, hG⟩ := exists_solve hA S
  have hx : G q = x := by
    have h0 : G q - x = 0 := by
      refine eq_zero_of_quad hA (Finset.sum_nonpos fun k _ => ?_)
      rw [Matrix.mulVec_sub]
      simp only [Pi.sub_apply]
      by_cases hk : k ∈ S
      · rw [(hG q).2 k hk, h.2.2.1 k hk, sub_self, mul_zero]
      · rw [(hG q).1 k hk, h.2.1 k hk, sub_self, zero_mul]
    exact sub_eq_zero.1 h0
  have hGc : Continuous G := LinearMap.continuous_of_finiteDimensional G
  have hAc : Continuous fun q => A *ᵥ G q := Continuous.matrix_mulVec continuous_const hGc
  have h1 : ∀ᶠ q' in 𝓝 q, ∀ k ∈ S, 0 < G q' k := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((continuous_apply k).comp hGc).continuousAt.eventually_const_lt ?_
    simpa [hx] using h.1 k hk
  have h2 : ∀ᶠ q' in 𝓝 q, ∀ k, k ∉ S → q' k < (A *ᵥ G q') k := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : k ∈ S
    · exact Filter.Eventually.of_forall fun _ hk' => absurd hk hk'
    · have := (continuous_apply k).continuousAt.eventually_lt
        ((continuous_apply k).comp hAc).continuousAt (x₀ := q)
        (by simpa [hx] using h.2.2.2 k hk)
      filter_upwards [this] with q' hq' _ using hq'
  filter_upwards [h1, h2] with q' h1 h2
  exact ⟨G q', h1, (hG q').1, (hG q').2, h2⟩

end CovarianceBlocksPortfolioReentry
