/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Blocks

/-!
# The set `T(C, D)`

Let `C` be a positive definite rational matrix on at least two assets and let the scales be
positive rational numbers. Then `T(C, D)` is read off from the solution of the problem without
the budget constraint for the data `1 / dᵢ`. When every component has type A or type B, the sets
`T(C, D)` that occur as the scales vary are exactly the sets that contain every asset of every
type B component and meet every type A component.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {d mu : Fin n → ℚ}

/-- The real form of a rational matrix. -/
local notation:max "ℛ" C:max => Matrix.map C (fun q : ℚ => (q : ℝ))

/-- At `t = 0` the returns do not matter. -/
theorem isOptimal_zero_iff {v : Fin n → ℝ} : IsOptimal C d mu 0 v ↔ IsOptimal C d 0 0 v := by
  simp [IsOptimal, objective]

/-- At `t = 0` the gap compares the marginal variance with the variance. -/
theorem gap_zero (v : Fin n → ℝ) (i : Fin n) :
    gap C d mu 0 v i = ((scaledCov C d) *ᵥ v) i - v ⬝ᵥ (scaledCov C d) *ᵥ v := by
  simp [gap, dotProduct]

/-- Membership in `T(C, D)` in terms of the gap of the minimum-variance portfolio. -/
theorem mem_tieSet_iff_gap (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {v : Fin n → ℝ}
    (hv : IsOptimal C d 0 0 v) (i : Fin n) : i ∈ tieSet C d ↔ gap C d 0 0 v i = 0 := by
  rw [gap_zero, sub_eq_zero]
  constructor
  · rintro ⟨v', hv', h⟩
    rwa [isOptimal_unique hC hd hv' hv] at h
  · exact fun h => ⟨v, hv, h⟩

/-- Some asset of a portfolio has positive weight. -/
theorem IsPortfolio.exists_pos {w : Fin n → ℝ} (h : IsPortfolio w) : ∃ i, 0 < w i := by
  by_contra hno
  push Not at hno
  have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hno i
  rw [h.2] at this
  linarith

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
  have _ := hn
  have h1 : ∀ i, 0 < v i → gap C d 0 0 v i = 0 := fun i hi =>
    (mul_eq_zero.1 ((hv.kkt hC hd).2 i)).resolve_left hi.ne'
  refine ⟨fun i hi => (mem_tieSet_iff_gap hC hd hv i).2 (h1 i hi), fun i => ?_⟩
  rw [mem_tieSet_iff_gap hC hd hv i, gap_zero, sub_eq_zero]
  constructor
  · intro h j hj
    have := h1 j hj
    rw [gap_zero, sub_eq_zero] at this
    exact h.trans this.symm
  · intro h
    obtain ⟨j, hj⟩ := hv.1.exists_pos
    have := h1 j hj
    rw [gap_zero, sub_eq_zero] at this
    exact (h j hj).trans this

/-- The minimum-variance portfolio gives the solution for the data `1 / dᵢ`, and the assets in
`T(C, D)` are those with zero gap there. -/
theorem exists_unit_sol (hn : 0 < n) (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) :
    ∃ z : Fin n → ℝ, IsSol (ℛ C) (fun i => 1 / (d i : ℝ)) z ∧
      ∀ i, i ∈ tieSet C d ↔ (ℛ C *ᵥ z) i = 1 / d i := by
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  obtain ⟨v, hv⟩ := exists_isOptimal hn C d 0 0
  obtain ⟨h1, h2⟩ := hv.kkt hC hd
  set V := v ⬝ᵥ (scaledCov C d) *ᵥ v with hV
  have hV0 : 0 < V := by
    have hne : v ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := hv.1.exists_pos
      exact lt_irrefl _ hi
    simpa using (scaledCov_posDef hC hd).dotProduct_mulVec_pos hne
  have key : ∀ i, (ℛ C *ᵥ fun i => (d i : ℝ) * v i / V) i - 1 / d i =
      gap C d 0 0 v i / (d i * V) := by
    intro i
    have e : (fun i => (d i : ℝ) * v i / V) = V⁻¹ • fun i => (d i : ℝ) * v i := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hi := (hdr i).ne'
    rw [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, gap_zero, scaledCov_mulVec, ← hV]
    field_simp
  have hpos : ∀ i, 0 < (d i : ℝ) * V := fun i => mul_pos (hdr i) hV0
  refine ⟨fun i => (d i : ℝ) * v i / V, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · exact div_nonneg (mul_nonneg (hdr i).le (hv.1.1 i)) hV0.le
  · rw [← sub_nonneg, key]
    exact div_nonneg (h1 i) (hpos i).le
  · rw [key]
    have : (d i : ℝ) * v i / V * (gap C d 0 0 v i / (d i * V)) =
        (v i * gap C d 0 0 v i) * (d i / V / (d i * V)) := by ring
    rw [this, h2, zero_mul]
  · rw [mem_tieSet_iff_gap hC hd hv i, ← sub_eq_zero (b := 1 / (d i : ℝ)), key,
      div_eq_zero_iff, or_iff_left (hpos i).ne']

/-- When every component has one of the two types, an asset in `T(C, D)` held at some
parameter is held at every smaller positive parameter. -/
theorem held_before (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i)
    (hK : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
    {t₁ t₂ : ℝ} {w₁ w₂ : Fin n → ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂)
    (h1 : IsOptimal C d mu t₁ w₁) (h2 : IsOptimal C d mu t₂ w₂) {i : Fin n}
    (hi : i ∈ tieSet C d) (p2 : 0 < w₂ i) : 0 < w₁ i := by
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  have t2 : 0 < t₂ := h0.trans h12
  obtain ⟨u₁, s1, -⟩ := h1.exists_sol hC hd h0
  obtain ⟨u₂, s2, -⟩ := h2.exists_sol hC hd t2
  obtain ⟨z, hz, hzi⟩ := exists_unit_sol i.pos hC hd
  have := sol_persist hC hd hK (exists_sol_order hC hd h0 h12 h1.1 h2.1 s1 s2) s2 s1 hz
    ((hzi i).1 hi) (div_pos (mul_pos (hdr i) p2) t2)
  exact (mul_pos_iff_of_pos_left (hdr i)).1 ((div_pos_iff_of_pos_right h0).1 this)

/-- Every asset of a type B component lies in `T(C, D)`. -/
theorem typeB_subset_tieSet (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i)
    {K : (covGraph C).ConnectedComponent} (h : TypeB C K.supp) : K.supp ⊆ tieSet C d := by
  intro i hi
  have hdi : (0 : ℝ) < 1 / d i := one_div_pos.2 (by exact_mod_cast hd i)
  obtain ⟨z, hz, hzi⟩ := exists_unit_sol i.pos hC hd
  rw [hzi]
  by_contra hne
  have h0 : z i = 0 := (mul_eq_zero.1 (hz.2.2 i)).resolve_right (sub_ne_zero.2 hne)
  have h1 : (ℛ C *ᵥ z) i ≤ 0 := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonpos fun k _ => ?_
    by_cases hki : k = i
    · rw [hki, h0, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (typeB_row hC h i hi k hki) (hz.1 k)
  linarith [hz.2.1 i]

/-- Every component contains an asset in `T(C, D)`. -/
theorem supp_inter_tieSet (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i)
    (K : (covGraph C).ConnectedComponent) : (K.supp ∩ tieSet C d).Nonempty := by
  obtain ⟨i, hi⟩ : K.supp.Nonempty := by
    induction K using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact ⟨v, by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]⟩
  obtain ⟨z, hz, hzi⟩ := exists_unit_sol i.pos hC hd
  by_contra hno
  have h0 : ∀ k ∈ K.supp, z k = 0 := by
    intro k hk
    refine (mul_eq_zero.1 (hz.2.2 k)).resolve_right (sub_ne_zero.2 fun h => hno ?_)
    exact ⟨k, hk, (hzi k).2 h⟩
  have h1 : (ℛ C *ᵥ z) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ K.supp
    · rw [h0 k hk, mul_zero]
    · rw [comp_zero' hC K i hi k hk, zero_mul]
  have hdi : (0 : ℝ) < 1 / d i := one_div_pos.2 (by exact_mod_cast hd i)
  linarith [hz.2.1 i]

/-- Every set that contains the type B components and meets the type A components occurs as
`T(C, D)`, when every component has one of the two types. -/
theorem exists_scale_of_set (hn : 0 < n) (hC : (ℛ C).PosDef)
    (hK : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
    {U : Set (Fin n)}
    (hB : ∀ K : (covGraph C).ConnectedComponent, TypeB C K.supp → K.supp ⊆ U)
    (hA : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp → (K.supp ∩ U).Nonempty) :
    ∃ d : Fin n → ℚ, (∀ i, 0 < d i) ∧ tieSet C d = U := by
  classical
  let κ : Fin n → (covGraph C).ConnectedComponent := (covGraph C).connectedComponentMk
  have hκ : ∀ i, i ∈ (κ i).supp := fun i => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hκ' : ∀ (K : (covGraph C).ConnectedComponent) (i : Fin n), i ∈ K.supp → κ i = K :=
    fun K i hi => by rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at hi
  let h : Fin n → ℚ := fun k => if k ∈ U ∧ TypeA C (κ k).supp then 1 else 0
  have h0 : ∀ k, 0 ≤ h k := fun k => by
    simp only [h]
    split_ifs <;> norm_num
  let f : Fin n → ℚ := fun k => ∑ j, C k j * h j
  have hf : ∀ i, TypeA C (κ i).supp → 0 < f i := by
    intro i hi
    obtain ⟨j, hj, hjU⟩ := hA (κ i) hi
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hk : k ∈ (κ i).supp
      · exact mul_nonneg (typeA_pos hC hi i (hκ i) k hk).le (h0 k)
      · rw [comp_zero hC _ (hκ i) hk, zero_mul]
    · have : h j = 1 := by
        simp only [h]
        rw [hκ' _ j hj]
        simp [hjU, hi]
      rw [this, mul_one]
      exact typeA_pos hC hi i (hκ i) j hj
  let b : Fin n → ℚ := fun k => if TypeA C (κ k).supp then (if k ∈ U then f k else f k / 2) else 1
  have hb : ∀ k, 0 < b k := by
    intro k
    simp only [b]
    split_ifs with h1 h2
    · exact hf k h1
    · exact half_pos (hf k h1)
    · exact one_pos
  have hd : ∀ k, 0 < 1 / b k := fun k => one_div_pos.2 (hb k)
  refine ⟨fun k => 1 / b k, hd, ?_⟩
  obtain ⟨z, hz, hzi⟩ := exists_unit_sol hn hC hd
  have hdb : ∀ k, 1 / ((1 / b k : ℚ) : ℝ) = b k := fun k => by
    push_cast
    rw [one_div_one_div]
  ext i
  rcases hK (κ i) with hAi | hBi
  · -- on a type A component the solution is the indicator of the set
    have hreal : ∀ k, (ℛ C *ᵥ fun j => (h j : ℝ)) k = f k := by
      intro k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, f]
      push_cast
      rfl
    have heq : ∀ k ∈ (κ i).supp, z k = h k := by
      refine sol_unique_on hC (comp_zero' hC (κ i)) (q := fun k => 1 / ((1 / b k : ℚ) : ℝ))
        (fun k _ => ⟨hz.1 k, hz.2.1 k, hz.2.2 k⟩) fun k hk => ?_
      have hkA : TypeA C (κ k).supp := by rwa [hκ' _ k hk]
      rw [hreal, hdb]
      refine ⟨by exact_mod_cast h0 k, ?_, ?_⟩
      · have : b k ≤ f k := by
          simp only [b, hkA, ite_true]
          split_ifs
          · exact le_rfl
          · linarith [hf k hkA]
        exact_mod_cast this
      · by_cases hkU : k ∈ U
        · have : b k = f k := by simp [b, hkA, hkU]
          rw [this, sub_self, mul_zero]
        · have : h k = 0 := by simp [h, hkU]
          rw [this, Rat.cast_zero, zero_mul]
    have hzf : (ℛ C *ᵥ z) i = f i := by
      rw [← hreal]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ (κ i).supp
      · rw [heq k hk]
      · rw [comp_zero' hC (κ i) i (hκ i) k hk, zero_mul, zero_mul]
    rw [hzi, hzf, hdb]
    by_cases hiU : i ∈ U
    · simp [b, hAi, hiU]
    · have hfi := hf i hAi
      simp only [b, hAi, hiU, ite_true, ite_false, iff_false]
      intro h
      have : f i = f i / 2 := by exact_mod_cast h
      linarith
  · exact ⟨fun _ => hB (κ i) hBi (hκ i), fun _ => typeB_subset_tieSet hC hd hBi (hκ i)⟩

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
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨fun K h => typeB_subset_tieSet hC hd h, fun K _ => supp_inter_tieSet hC hd K⟩
  · rintro ⟨hB, hA⟩
    exact exists_scale_of_set (by lia) hC hK hB hA

/-- A set that contains the type B components and meets the type A components has a subset of
the same kind with exactly `c_A + n_B` elements. -/
theorem exists_min_subset (hC : (ℛ C).PosDef) {U : Set (Fin n)}
    (hB : ∀ K : (covGraph C).ConnectedComponent, TypeB C K.supp → K.supp ⊆ U)
    (hA : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp → (K.supp ∩ U).Nonempty) :
    ∃ U₀ ⊆ U, U₀.ncard = numTypeA C + numTypeBAssets C ∧
      (∀ K : (covGraph C).ConnectedComponent, TypeB C K.supp → K.supp ⊆ U₀) ∧
      ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp → (K.supp ∩ U₀).Nonempty := by
  let P := {K : (covGraph C).ConnectedComponent // TypeA C K.supp}
  let r : P → Fin n := fun K => (hA K.1 K.2).choose
  have hr : ∀ K : P, r K ∈ K.1.supp ∩ U := fun K => (hA K.1 K.2).choose_spec
  have hmk : ∀ (K : (covGraph C).ConnectedComponent) (i : Fin n), i ∈ K.supp →
      (covGraph C).connectedComponentMk i = K := fun K i hi => by
    rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at hi
  have hinj : Function.Injective r := by
    intro K L hKL
    refine Subtype.ext ?_
    rw [← hmk K.1 _ (hr K).1, ← hmk L.1 _ (hr L).1, hKL]
  let TB : Set (Fin n) := {i | TypeB C ((covGraph C).connectedComponentMk i).supp}
  have hdisj : Disjoint (Set.range r) TB := by
    rw [Set.disjoint_left]
    rintro _ ⟨K, rfl⟩ h
    have h' : TypeB C ((covGraph C).connectedComponentMk (r K)).supp := h
    rw [hmk K.1 _ (hr K).1] at h'
    exact not_typeA_and_typeB hC K.2 h'
  refine ⟨Set.range r ∪ TB, ?_, ?_, fun K hK i hi => ?_, fun K hK => ?_⟩
  · rintro i (⟨K, rfl⟩ | hi)
    · exact (hr K).2
    · exact hB _ hi (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff])
  · rw [Set.ncard_union_eq hdisj, Set.ncard_range_of_injective hinj]
    rfl
  · refine Or.inr ?_
    change TypeB C ((covGraph C).connectedComponentMk i).supp
    rwa [hmk K i hi]
  · exact ⟨r ⟨K, hK⟩, (hr ⟨K, hK⟩).1, Or.inl ⟨⟨K, hK⟩, rfl⟩⟩

end CovarianceBlocksPortfolioReentry
