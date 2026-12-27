/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Path

/-!
# Components of the two types and holding sets

On a type B component the solution of the problem without the budget constraint increases with
the parameter. This is classical (Cottle 1972; Cottle, Pang and Stone, Proposition 4.8.6). On a
type A component the vector `Cx` is the least feasible one. Let `C` be rational and positive
definite, let the scales be positive rational numbers, and let every component have one of the
two types. Then these facts show that, among the parameters `t > 0`, an asset that leaves the
optimal portfolio does not come back, and an asset in `T(C, D)` that is absent at a positive
parameter stays absent at all larger parameters.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {d mu : Fin n → ℚ}

/-- The real form of a rational matrix. -/
local notation:max "ℛ" C:max => Matrix.map C (fun q : ℚ => (q : ℝ))

/-- A rational matrix with positive definite real form is symmetric. -/
theorem rat_symm (hC : (ℛ C).PosDef) (i j : Fin n) : C i j = C j i := by
  have := posDef_symm hC i j
  simpa using this

/-- Adjacency in the covariance graph. -/
theorem covGraph_adj_iff (hC : (ℛ C).PosDef) {i j : Fin n} :
    (covGraph C).Adj i j ↔ i ≠ j ∧ C i j ≠ 0 := by
  simp only [covGraph, SimpleGraph.fromRel_adj, rat_symm hC j i, or_self]

/-- Entries between a component and its complement vanish. -/
theorem comp_zero (hC : (ℛ C).PosDef) (K : (covGraph C).ConnectedComponent) {i j : Fin n}
    (hi : i ∈ K.supp) (hj : j ∉ K.supp) : C i j = 0 := by
  by_contra h
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have ha : (covGraph C).Adj i j := (covGraph_adj_iff hC).2 ⟨hij, h⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hi hj
  exact hj ((SimpleGraph.ConnectedComponent.sound ha.symm.reachable).trans hi)

/-- Real form of `comp_zero`. -/
theorem comp_zero' (hC : (ℛ C).PosDef) (K : (covGraph C).ConnectedComponent) :
    ∀ i ∈ K.supp, ∀ j, j ∉ K.supp → (ℛ C) i j = 0 := by
  intro i hi j hj
  simp [comp_zero hC K hi hj]

/-- A set that meets a component and is closed under adjacency contains the component. -/
theorem supp_subset_of_closed {K : (covGraph C).ConnectedComponent} {W : Set (Fin n)}
    {a : Fin n} (ha : a ∈ K.supp) (haW : a ∈ W)
    (hcl : ∀ k ∈ W, ∀ l, (covGraph C).Adj k l → l ∈ W) : K.supp ⊆ W := by
  intro b hb
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hb
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
  clear ha hb
  induction p with
  | nil => exact haW
  | cons h p ih => exact ih (hcl _ haW _ h)

/-- The rational inverse and its real form. -/
theorem exists_inverse (hC : (ℛ C).PosDef) : ∃ N : Matrix (Fin n) (Fin n) ℚ,
    C * N = 1 ∧ (ℛ N).PosDef ∧ (ℛ C) * (ℛ N) = 1 ∧ (ℛ N) * (ℛ C) = 1 := by
  have hmap : ∀ M : Matrix (Fin n) (Fin n) ℚ, ℛ M = (Rat.castHom ℝ).mapMatrix M := fun _ => rfl
  have hdet : C.det ≠ 0 := by
    intro h
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 hC.isUnit
    rw [hmap, ← RingHom.map_det, h, map_zero] at h1
    exact not_isUnit_zero h1
  have h1 : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have h2 : (ℛ C) * (ℛ C⁻¹) = 1 := by
    rw [hmap, hmap, ← map_mul, h1, map_one]
  refine ⟨C⁻¹, h1, ?_, h2, mul_eq_one_comm.1 h2⟩
  rw [← Matrix.inv_eq_right_inv h2]
  exact hC.inv

/-- For a set whose rows vanish outside it, the block of the inverse inverts the block. -/
theorem block_mul_block {N : Matrix (Fin n) (Fin n) ℚ} (hN : C * N = 1) (K : Set (Fin n))
    [Fintype K] [DecidableEq K] (hout : ∀ i ∈ K, ∀ j, j ∉ K → C i j = 0) :
    block C K * block N K = 1 := by
  classical
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have h1 : (block C K * block N K) ⟨i, hi⟩ ⟨j, hj⟩ = ∑ k : K, C i k * N k j := rfl
  have h2 : ∑ k ∈ Finset.univ.filter (· ∈ K), C i k * N k j = ∑ k : K, C i k * N k j :=
    Finset.sum_subtype _ (by simp) _
  have h3 : ∑ k ∈ Finset.univ.filter (· ∈ K), C i k * N k j = ∑ k, C i k * N k j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    rw [hout i hi k (by simpa using hk), zero_mul]
  rw [h1, ← h2, h3, ← Matrix.mul_apply, hN, Matrix.one_apply, Matrix.one_apply]
  simp

/-- Type A of a component in terms of the inverse of the whole matrix. -/
theorem typeA_supp_iff (hC : (ℛ C).PosDef) {N : Matrix (Fin n) (Fin n) ℚ} (hN : C * N = 1)
    (K : (covGraph C).ConnectedComponent) :
    TypeA C K.supp ↔ (∀ i ∈ K.supp, ∀ j ∈ K.supp, 0 ≤ C i j) ∧
      ∀ i ∈ K.supp, ∀ j ∈ K.supp, i ≠ j → N i j ≤ 0 := by
  classical
  rw [typeA_iff_of_mul_eq_one
    (block_mul_block hN K.supp fun i hi j hj => comp_zero hC K hi hj)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi j hj => h1 ⟨i, hi⟩ ⟨j, hj⟩, fun i hi j hj hij =>
      h2 ⟨i, hi⟩ ⟨j, hj⟩ fun e => hij (congrArg Subtype.val e)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => h1 i i.2 j j.2, fun i j hij =>
      h2 i i.2 j j.2 fun e => hij (Subtype.ext e)⟩

/-- On a type A component the real inverse has nonpositive entries off the diagonal. -/
theorem typeA_inverse_row (hC : (ℛ C).PosDef) {N : Matrix (Fin n) (Fin n) ℚ}
    (hN : C * N = 1) (hN' : (ℛ C) * (ℛ N) = 1) {K : (covGraph C).ConnectedComponent}
    (h : TypeA C K.supp) : (∀ i ∈ K.supp, ∀ j, j ≠ i → (ℛ N) i j ≤ 0) ∧
      ∀ i ∈ K.supp, ∀ j, j ∉ K.supp → (ℛ N) i j = 0 := by
  have h0 := inverse_zero_off hC (comp_zero' hC K) hN'
  refine ⟨fun i hi j hj => ?_, h0⟩
  by_cases hjK : j ∈ K.supp
  · have := ((typeA_supp_iff hC hN K).1 h).2 i hi j hjK (Ne.symm hj)
    simpa using this
  · exact (h0 i hi j hjK).le

/-- On a type B component the rows are nonpositive off the diagonal. -/
theorem typeB_row (hC : (ℛ C).PosDef) {K : (covGraph C).ConnectedComponent}
    (h : TypeB C K.supp) : ∀ i ∈ K.supp, ∀ j, j ≠ i → (ℛ C) i j ≤ 0 := by
  intro i hi j hj
  by_cases hjK : j ∈ K.supp
  · have := h.2 ⟨i, hi⟩ ⟨j, hjK⟩ fun e => hj (congrArg Subtype.val e).symm
    simpa [block] using this
  · exact (comp_zero' hC K i hi j hjK).le

/-- On a type A component all covariances are strictly positive. -/
theorem typeA_pos (hC : (ℛ C).PosDef) {K : (covGraph C).ConnectedComponent}
    (h : TypeA C K.supp) : ∀ i ∈ K.supp, ∀ j ∈ K.supp, 0 < C i j := by
  obtain ⟨N, hN, hNp, hCN, hNC⟩ := exists_inverse hC
  obtain ⟨hN1, hN2⟩ := typeA_inverse_row hC hN hCN h
  have hpos := ((typeA_supp_iff hC hN K).1 h).1
  intro i hi j hj
  refine lt_of_le_of_ne (hpos i hi j hj) fun h0 => ?_
  -- the indices of the component whose entry with `j` vanishes
  set Z : Set (Fin n) := {k | k ∈ K.supp ∧ C k j = 0} with hZ
  have hNZ : ∀ k ∈ Z, ∀ l, l ∉ Z → (ℛ N) k l = 0 := by
    intro k hk l hl
    by_cases hlK : l ∈ K.supp
    · have hkj : k ≠ j := by
        rintro rfl
        have := hC.diag_pos (i := k)
        simp only [Matrix.map_apply, hk.2, Rat.cast_zero] at this
        exact lt_irrefl _ this
      have hsum : ∑ m, (ℛ N) k m * (ℛ C) m j = 0 := by
        rw [← Matrix.mul_apply, hNC, Matrix.one_apply_ne hkj]
      have hterm : ∀ m ∈ Finset.univ, (ℛ N) k m * (ℛ C) m j ≤ 0 := by
        intro m _
        by_cases hmk : m = k
        · rw [hmk]
          simp [hk.2]
        · by_cases hmK : m ∈ K.supp
          · refine mul_nonpos_of_nonpos_of_nonneg (hN1 k hk.1 m hmk) ?_
            simpa using hpos m hmK j hj
          · rw [hN2 k hk.1 m hmK, zero_mul]
      have hl0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hsum l (Finset.mem_univ l)
      rcases mul_eq_zero.1 hl0 with h1 | h1
      · exact h1
      · exact absurd ⟨hlK, by simpa using h1⟩ hl
    · exact hN2 k hk.1 l hlK
  have hCZ := inverse_zero_off hNp hNZ hNC
  have hiZ : i ∈ Z := ⟨hi, h0.symm⟩
  have hsub : K.supp ⊆ Z := by
    refine supp_subset_of_closed hi hiZ fun k hk l hkl => ?_
    by_contra hl
    have := hCZ k hk l hl
    exact ((covGraph_adj_iff hC).1 hkl).2 (by simpa using this)
  have := hC.diag_pos (i := j)
  simp only [Matrix.map_apply, (hsub hj).2, Rat.cast_zero] at this
  exact lt_irrefl _ this

/-- A component does not have both types. -/
theorem not_typeA_and_typeB (hC : (ℛ C).PosDef) {K : (covGraph C).ConnectedComponent}
    (hA : TypeA C K.supp) (hB : TypeB C K.supp) : False := by
  obtain ⟨a, ha, b, hb, hab⟩ := hB.1
  have h1 := typeA_pos hC hA a ha b hb
  have h2 := hB.2 ⟨a, ha⟩ ⟨b, hb⟩ fun e => hab (congrArg Subtype.val e)
  exact absurd h1 (not_lt.2 h2)

/-- On a type A component a positive coordinate of a feasible vector with zero gap forces a
positive coordinate of the solution. -/
theorem pos_of_typeA (hC : (ℛ C).PosDef) {K : (covGraph C).ConnectedComponent}
    (h : TypeA C K.supp) {q x x' : Fin n → ℝ} (hx : IsSol (ℛ C) q x) (h0 : ∀ k, 0 ≤ x' k)
    (hq : ∀ k, q k ≤ (ℛ C *ᵥ x') k) {i : Fin n} (hi : i ∈ K.supp)
    (hqi : (ℛ C *ᵥ x') i = q i) (hpos : 0 < x' i) : 0 < x i := by
  obtain ⟨N, hN, hNp, hCN, hNC⟩ := exists_inverse hC
  obtain ⟨hN1, hN2⟩ := typeA_inverse_row hC hN hCN h
  set δ : Fin n → ℝ := ℛ C *ᵥ (x - x') with hδ
  have hNδ : ℛ N *ᵥ δ = x - x' := by
    rw [hδ, Matrix.mulVec_mulVec, hNC, Matrix.one_mulVec]
  have hδk : ∀ k, δ k = (ℛ C *ᵥ x) k - (ℛ C *ᵥ x') k := fun k => by
    rw [hδ, Matrix.mulVec_sub, Pi.sub_apply]
  have hle : ∀ k ∈ K.supp, δ k ≤ 0 := by
    refine nonpos_of_zmatrix hNp hN1 hN2 fun k hk hdk => ?_
    rw [hNδ, Pi.sub_apply]
    rw [hδk] at hdk
    have hgap : 0 < (ℛ C *ᵥ x) k - q k := by linarith [hq k]
    have : x k = 0 := (mul_eq_zero.1 (hx.2.2 k)).resolve_right hgap.ne'
    linarith [h0 k]
  have hδi : δ i = 0 := le_antisymm (hle i hi) (by rw [hδk, hqi]; linarith [hx.2.1 i])
  have hge : 0 ≤ (ℛ N *ᵥ δ) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun k _ => ?_
    by_cases hki : k = i
    · rw [hki, hδi, mul_zero]
    · by_cases hk : k ∈ K.supp
      · exact mul_nonneg_of_nonpos_of_nonpos (hN1 i hi k hki) (hle k hk)
      · rw [hN2 i hi k hk, zero_mul]
  rw [hNδ, Pi.sub_apply] at hge
  linarith

/-- On a type B component the solution increases with the data. This is classical (Cottle 1972;
Cottle, Pang and Stone, Proposition 4.8.6). -/
theorem mono_of_typeB (hC : (ℛ C).PosDef) {K : (covGraph C).ConnectedComponent}
    (h : TypeB C K.supp) {q q' x x' : Fin n → ℝ} (hx : IsSol (ℛ C) q x)
    (hx' : IsSol (ℛ C) q' x') (hq : ∀ k, q k ≤ q' k) : ∀ i ∈ K.supp, x i ≤ x' i := by
  have : ∀ i ∈ K.supp, (x - x') i ≤ 0 := by
    refine nonpos_of_zmatrix hC (typeB_row hC h) (comp_zero' hC K) fun k _ hk => ?_
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    simp only [Pi.sub_apply] at hk
    have hp : 0 < x k := by linarith [hx'.1 k]
    have h1 : (ℛ C *ᵥ x) k - q k = 0 := (mul_eq_zero.1 (hx.2.2 k)).resolve_left hp.ne'
    linarith [hx'.2.1 k, hq k]
  intro i hi
  have := this i hi
  simp only [Pi.sub_apply] at this
  linarith

/-- Along the line of data, positivity of a coordinate at two parameters gives positivity in
between, when every component has one of the two types. -/
theorem sol_interval (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i)
    (hK : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
    {u₁ u₂ u₃ : ℝ} {x₁ x₂ x₃ : Fin n → ℝ} (h12 : u₁ < u₂) (h23 : u₂ < u₃)
    (h1 : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u₁) / d i) x₁)
    (h2 : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u₂) / d i) x₂)
    (h3 : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u₃) / d i) x₃) {i : Fin n}
    (p1 : 0 < x₁ i) (p3 : 0 < x₃ i) : 0 < x₂ i := by
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  have hi : i ∈ ((covGraph C).connectedComponentMk i).supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  rcases hK ((covGraph C).connectedComponentMk i) with hA | hB
  · set l := (u₃ - u₂) / (u₃ - u₁) with hl
    have h13 : 0 < u₃ - u₁ := by linarith
    have hl0 : 0 < l := div_pos (by linarith) h13
    have hl1 : 0 < 1 - l := by
      have : 1 - l = (u₂ - u₁) / (u₃ - u₁) := by
        rw [hl]
        field_simp
        ring
      rw [this]
      exact div_pos (by linarith) h13
    have hu : u₂ = l * u₁ + (1 - l) * u₃ := by
      rw [hl]
      field_simp
      ring
    have hq : ∀ k, ((mu k : ℝ) + u₂) / d k =
        l * (((mu k : ℝ) + u₁) / d k) + (1 - l) * (((mu k : ℝ) + u₃) / d k) := by
      intro k
      rw [hu]
      ring
    have hC' : ∀ k, (ℛ C *ᵥ (l • x₁ + (1 - l) • x₃)) k =
        l * (ℛ C *ᵥ x₁) k + (1 - l) * (ℛ C *ᵥ x₃) k := by
      intro k
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine pos_of_typeA hC hA h2 (x' := l • x₁ + (1 - l) • x₃) (fun k => ?_) (fun k => ?_) hi
      ?_ ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hl0.le (h1.1 k)) (mul_nonneg hl1.le (h3.1 k))
    · rw [hC', hq]
      exact add_le_add (mul_le_mul_of_nonneg_left (h1.2.1 k) hl0.le)
        (mul_le_mul_of_nonneg_left (h3.2.1 k) hl1.le)
    · have e1 := (mul_eq_zero.1 (h1.2.2 i)).resolve_left p1.ne'
      have e3 := (mul_eq_zero.1 (h3.2.2 i)).resolve_left p3.ne'
      rw [hC', hq, sub_eq_zero.1 e1, sub_eq_zero.1 e3]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos (mul_pos hl0 p1) (mul_pos hl1 p3)
  · refine p1.trans_le (mono_of_typeB hC hB h1 h2 (fun k => ?_) i hi)
    exact div_le_div_of_nonneg_right (by linarith) (hdr k).le

/-- A coordinate with zero gap for the data `1 / dᵢ` stays positive as the parameter grows,
when every component has one of the two types. -/
theorem sol_persist (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i)
    (hK : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
    {u₁ u₂ : ℝ} {x₁ x₂ z : Fin n → ℝ} (h12 : u₁ < u₂)
    (h1 : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u₁) / d i) x₁)
    (h2 : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u₂) / d i) x₂)
    (hz : IsSol (ℛ C) (fun i => 1 / (d i : ℝ)) z) {i : Fin n}
    (hzi : (ℛ C *ᵥ z) i = 1 / d i) (p1 : 0 < x₁ i) : 0 < x₂ i := by
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  have hi : i ∈ ((covGraph C).connectedComponentMk i).supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hs : 0 < u₂ - u₁ := sub_pos.2 h12
  rcases hK ((covGraph C).connectedComponentMk i) with hA | hB
  · have hq : ∀ k, ((mu k : ℝ) + u₂) / d k =
        ((mu k : ℝ) + u₁) / d k + (u₂ - u₁) * (1 / d k) := fun k => by ring
    have hC' : ∀ k, (ℛ C *ᵥ (x₁ + (u₂ - u₁) • z)) k =
        (ℛ C *ᵥ x₁) k + (u₂ - u₁) * (ℛ C *ᵥ z) k := by
      intro k
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine pos_of_typeA hC hA h2 (x' := x₁ + (u₂ - u₁) • z) (fun k => ?_) (fun k => ?_) hi
      ?_ ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (h1.1 k) (mul_nonneg hs.le (hz.1 k))
    · rw [hC', hq]
      exact add_le_add (h1.2.1 k) (mul_le_mul_of_nonneg_left (hz.2.1 k) hs.le)
    · have e1 := (mul_eq_zero.1 (h1.2.2 i)).resolve_left p1.ne'
      rw [hC', hq, sub_eq_zero.1 e1, hzi]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg p1 (mul_nonneg hs.le (hz.1 i))
  · refine p1.trans_le (mono_of_typeB hC hB h1 h2 (fun k => ?_) i hi)
    exact div_le_div_of_nonneg_right (by linarith) (hdr k).le

/-- The parameter `u` strictly decreases when `t` increases. -/
theorem exists_sol_order (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {t t' : ℝ} (ht : 0 < t)
    (htt' : t < t') {u u' : ℝ} {w w' : Fin n → ℝ} (hw : IsPortfolio w) (hw' : IsPortfolio w')
    (h : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u) / d i) (fun i => (d i : ℝ) * w i / t))
    (h' : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u') / d i) (fun i => (d i : ℝ) * w' i / t')) :
    u' < u := by
  refine param_lt_of_mass_lt hC h' h ?_
  rw [sum_rescaled hd hw.2, sum_rescaled hd hw'.2]
  exact one_div_lt_one_div_of_lt ht htt'

/-- When every component has one of the two types, an asset held at two positive parameters is
held in between. -/
theorem held_between (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i)
    (hK : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
    {t₁ t₂ t₃ : ℝ} {w₁ w₂ w₃ : Fin n → ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h1 : IsOptimal C d mu t₁ w₁) (h2 : IsOptimal C d mu t₂ w₂) (h3 : IsOptimal C d mu t₃ w₃)
    {i : Fin n} (p1 : 0 < w₁ i) (p3 : 0 < w₃ i) : 0 < w₂ i := by
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  have t2 : 0 < t₂ := h0.trans h12
  have t3 : 0 < t₃ := t2.trans h23
  obtain ⟨u₁, s1, -⟩ := h1.exists_sol hC hd h0
  obtain ⟨u₂, s2, -⟩ := h2.exists_sol hC hd t2
  obtain ⟨u₃, s3, -⟩ := h3.exists_sol hC hd t3
  have o1 := exists_sol_order hC hd h0 h12 h1.1 h2.1 s1 s2
  have o2 := exists_sol_order hC hd t2 h23 h2.1 h3.1 s2 s3
  have := sol_interval hC hd hK o2 o1 s3 s2 s1 (i := i)
    (div_pos (mul_pos (hdr i) p3) t3) (div_pos (mul_pos (hdr i) p1) h0)
  have h4 := (div_pos_iff_of_pos_right t2).1 this
  exact (mul_pos_iff_of_pos_left (hdr i)).1 h4

end CovarianceBlocksPortfolioReentry
