/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Generic
public import CovarianceBlocksPortfolioReentry.Ties

/-!
# Returns with many sets of held assets

For every positive definite rational matrix `C` on at least one asset and all positive rational
scales there are pairwise distinct rational returns with at least `2n - |T(C, D)|` distinct sets
of held assets that persist on a nonempty open interval of positive parameters. The returns are
chosen so that all assets are held at some positive parameter and so that no two distinct assets
both have zero weight and zero gap at the same positive parameter. Then the assets outside
`T(C, D)` enter at distinct parameters, and all assets except the one with the largest return
leave at distinct parameters.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix Filter Topology

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {d mu : Fin n → ℚ}

/-- The real form of a rational matrix. -/
local notation:max "ℛ" C:max => Matrix.map C (fun q : ℚ => (q : ℝ))

/-- The data for which some vector supported on `S` satisfies the equations at every coordinate
in `S` and at the two further coordinates `i` and `j`. -/
def degenerateData (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (i j : Fin n) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {q | ∃ x : Fin n → ℝ, (∀ k, k ∉ S → x k = 0) ∧
    ∀ k, (k ∈ S ∨ k = i ∨ k = j) → (A *ᵥ x) k = q k}
  zero_mem' := ⟨0, fun _ _ => rfl, fun k _ => by rw [Matrix.mulVec_zero]⟩
  add_mem' := by
    rintro q q' ⟨x, h1, h2⟩ ⟨x', h1', h2'⟩
    refine ⟨x + x', fun k hk => ?_, fun k hk => ?_⟩
    · rw [Pi.add_apply, h1 k hk, h1' k hk, add_zero]
    · rw [Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, h2 k hk, h2' k hk]
  smul_mem' := by
    rintro c q ⟨x, h1, h2⟩
    refine ⟨c • x, fun k hk => ?_, fun k hk => ?_⟩
    · rw [Pi.smul_apply, h1 k hk, smul_zero]
    · rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, h2 k hk]

/-- Adding one direction to the degenerate data still gives a proper subspace. -/
theorem degenerateData_sup_ne_top {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {S : Finset (Fin n)} {i j : Fin n} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (b : Fin n → ℝ) : degenerateData A S i j ⊔ Submodule.span ℝ {b} ≠ ⊤ := by
  -- a degenerate datum supported on `i` and `j` vanishes there
  have hzero : ∀ q ∈ degenerateData A S i j, (∀ k ∈ S, q k = 0) → q i = 0 ∧ q j = 0 := by
    rintro q ⟨x, h1, h2⟩ hq
    have hx : x = 0 := by
      refine eq_zero_of_quad hA (Finset.sum_nonpos fun k _ => ?_)
      by_cases hk : k ∈ S
      · rw [h2 k (Or.inl hk), hq k hk, mul_zero]
      · rw [h1 k hk, zero_mul]
    rw [← h2 i (Or.inr (Or.inl rfl)), ← h2 j (Or.inr (Or.inr rfl)), hx, Matrix.mulVec_zero]
    exact ⟨rfl, rfl⟩
  intro htop
  have hmem : ∀ q : Fin n → ℝ, ∃ y ∈ degenerateData A S i j, ∃ c : ℝ, y + c • b = q := by
    intro q
    have : q ∈ degenerateData A S i j ⊔ Submodule.span ℝ {b} := htop ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.1 this
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨y, hy, c, h⟩
  obtain ⟨y, hy, c, h1⟩ := hmem (Pi.single i 1)
  obtain ⟨y', hy', c', h2⟩ := hmem (Pi.single j 1)
  have hS1 : ∀ k ∈ S, (Pi.single i (1 : ℝ) : Fin n → ℝ) k = 0 := fun k hk =>
    Pi.single_eq_of_ne (fun h : k = i => hi (h ▸ hk)) _
  have hS2 : ∀ k ∈ S, (Pi.single j (1 : ℝ) : Fin n → ℝ) k = 0 := fun k hk =>
    Pi.single_eq_of_ne (fun h : k = j => hj (h ▸ hk)) _
  have h3 : c' • y - c • y' = c' • Pi.single i (1 : ℝ) - c • Pi.single j (1 : ℝ) := by
    rw [← h1, ← h2, smul_add, smul_add, smul_smul, smul_smul, mul_comm c' c]
    abel
  have h4 := hzero _ (Submodule.sub_mem _ (Submodule.smul_mem _ c' hy)
    (Submodule.smul_mem _ c hy')) (fun k hk => by
      rw [h3, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hS1 k hk, hS2 k hk]
      simp)
  rw [h3] at h4
  have hc' : c' = 0 := by
    have := h4.1
    simpa [Pi.single_eq_of_ne hij] using this
  have hc : c = 0 := by
    have := h4.2
    simpa [Pi.single_eq_of_ne (Ne.symm hij)] using this
  rw [hc, zero_smul, add_zero] at h1
  have h5 := (hzero y hy fun k hk => by rw [h1, hS1 k hk]).1
  rw [h1] at h5
  simp at h5

/-- Between two parameters with the same set of held assets, that set does not change. -/
theorem held_const_between (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {t₁ t₂ t₃ : ℝ}
    {w₁ w₂ w₃ : Fin n → ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h1 : IsOptimal C d mu t₁ w₁)
    (h2 : IsOptimal C d mu t₂ w₂) (h3 : IsOptimal C d mu t₃ w₃) {S : Finset (Fin n)}
    (s1 : ∀ i, i ∈ S ↔ 0 < w₁ i) (s3 : ∀ i, i ∈ S ↔ 0 < w₃ i) : ∀ i, i ∈ S ↔ 0 < w₂ i := by
  obtain ⟨g1, c1⟩ := h1.kkt hC hd
  obtain ⟨g3, c3⟩ := h3.kkt hC hd
  have h13 : 0 < t₃ - t₁ := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = (t₃ - t₂) / (t₃ - t₁) := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ div_pos (by linarith) h13
  have hl1 : 0 < 1 - l := by
    have : 1 - l = (t₂ - t₁) / (t₃ - t₁) := by
      rw [hl]
      field_simp
      ring
    rw [this]
    exact div_pos (by linarith) h13
  have ht : t₂ = l * t₁ + (1 - l) * t₃ := by
    rw [hl]
    field_simp
    ring
  set v : Fin n → ℝ := l • w₁ + (1 - l) • w₃ with hv
  have hvi : ∀ i, v i = l * w₁ i + (1 - l) * w₃ i := fun i => by
    simp [hv]
  set N₁ := ∑ k, w₁ k * (((scaledCov C d) *ᵥ w₁) k - t₁ * mu k) with hN₁
  set N₃ := ∑ k, w₃ k * (((scaledCov C d) *ᵥ w₃) k - t₃ * mu k) with hN₃
  have key : ∀ i, ((scaledCov C d) *ᵥ v) i - t₂ * mu i - (l * N₁ + (1 - l) * N₃) =
      l * gap C d mu t₁ w₁ i + (1 - l) * gap C d mu t₃ w₃ i := by
    intro i
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, gap, gap, ← hN₁, ← hN₃]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ht]
    ring
  have hopt : IsOptimal C d mu t₂ v := by
    refine isOptimal_of_kkt hC hd mu t₂ v (l * N₁ + (1 - l) * N₃) ⟨fun i => ?_, ?_⟩
      (fun i => ?_) fun i => ?_
    · rw [hvi]
      exact add_nonneg (mul_nonneg hl0.le (h1.1.1 i)) (mul_nonneg hl1.le (h3.1.1 i))
    · simp only [hvi, Finset.sum_add_distrib, ← Finset.mul_sum, h1.1.2, h3.1.2]
      ring
    · rw [key]
      exact add_nonneg (mul_nonneg hl0.le (g1 i)) (mul_nonneg hl1.le (g3 i))
    · rw [key, hvi]
      by_cases hi : i ∈ S
      · rw [(mul_eq_zero.1 (c1 i)).resolve_left ((s1 i).1 hi).ne',
          (mul_eq_zero.1 (c3 i)).resolve_left ((s3 i).1 hi).ne']
        ring
      · have e1 : w₁ i = 0 := le_antisymm (not_lt.1 fun h => hi ((s1 i).2 h)) (h1.1.1 i)
        have e3 : w₃ i = 0 := le_antisymm (not_lt.1 fun h => hi ((s3 i).2 h)) (h3.1.1 i)
        rw [e1, e3]
        ring
  intro i
  rw [isOptimal_unique hC hd h2 hopt, hvi]
  constructor
  · exact fun hi => add_pos (mul_pos hl0 ((s1 i).1 hi)) (mul_pos hl1 ((s3 i).1 hi))
  · intro h
    by_contra hi
    have e1 : w₁ i ≤ 0 := not_lt.1 fun h => hi ((s1 i).2 h)
    have e3 : w₃ i ≤ 0 := not_lt.1 fun h => hi ((s3 i).2 h)
    linarith [mul_nonneg hl0.le (neg_nonneg.2 e1), mul_nonneg hl1.le (neg_nonneg.2 e3)]

/-- Just after every parameter the set of held assets is constant. -/
theorem exists_right_germ (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {w : ℝ → Fin n → ℝ}
    (hw : ∀ t, IsOptimal C d mu t (w t)) (e : ℝ) :
    ∃ S : Finset (Fin n), ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Set.Ioo e (e + ε), ∀ i, i ∈ S ↔ 0 < w t i := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), ∃ᶠ t in 𝓝[>] e, ∀ i, i ∈ S ↔ 0 < w t i := by
    by_contra hno
    rw [not_exists] at hno
    have h1 : ∀ᶠ t in 𝓝[>] e, ∀ S : Finset (Fin n), ¬ ∀ i, i ∈ S ↔ 0 < w t i := by
      rw [Filter.eventually_all]
      exact fun S => Filter.not_frequently.1 fun h => hno S h
    obtain ⟨t, ht⟩ := h1.exists
    exact ht (Finset.univ.filter fun i => 0 < w t i) fun i => by simp
  have hpick : ∀ r, e < r → ∃ t, e < t ∧ t < r ∧ ∀ i, i ∈ S ↔ 0 < w t i := by
    intro r hr
    obtain ⟨t, h1, h2⟩ := (hS.and_eventually (Ioo_mem_nhdsGT hr)).exists
    exact ⟨t, h2.1, h2.2, h1⟩
  obtain ⟨t₃, h3, -, s3⟩ := hpick (e + 1) (by linarith)
  refine ⟨S, t₃ - e, by linarith, fun t ht => ?_⟩
  obtain ⟨t₁, h1, h1t, s1⟩ := hpick t ht.1
  exact held_const_between hC hd h1t (by linarith [ht.2]) (hw t₁) (hw t) (hw t₃) s1 s3

/-- The first zero after a parameter with positive value. -/
theorem exists_zero_right {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t) {a b : ℝ}
    (hab : a < b) (ha : 0 < f a) (hb : f b = 0) :
    ∃ e, a < e ∧ e ≤ b ∧ f e = 0 ∧ ∀ t, a ≤ t → t < e → 0 < f t := by
  have hcomp : IsCompact (Set.Icc a b ∩ {t | f t = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨e, ⟨he, hfe⟩, hmin⟩ := hcomp.exists_isLeast ⟨b, ⟨hab.le, le_rfl⟩, hb⟩
  have hfe : f e = 0 := hfe
  refine ⟨e, lt_of_le_of_ne he.1 ?_, he.2, hfe, fun t h1 h2 => ?_⟩
  · rintro rfl
    exact ha.ne' hfe
  · refine lt_of_le_of_ne (h0 t) fun h => ?_
    exact absurd (hmin ⟨⟨h1, h2.le.trans he.2⟩, h.symm⟩) (not_le.2 h2)

/-- The last zero before a parameter with positive value. -/
theorem exists_zero_left {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t) {a b : ℝ}
    (hab : a < b) (ha : f a = 0) (hb : 0 < f b) :
    ∃ e, a ≤ e ∧ e < b ∧ f e = 0 ∧ ∀ t, e < t → t ≤ b → 0 < f t := by
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_zero_right (f := fun t => f (-t))
    (hf.comp continuous_neg) (fun t => h0 (-t)) (neg_lt_neg hab) (by simpa using hb)
    (by simpa using ha)
  refine ⟨-e, by linarith, by linarith, h3, fun t h5 h6 => ?_⟩
  simpa using h4 (-t) (by linarith) (by linarith)

/-- A continuous function that vanishes just after a point vanishes there. -/
theorem eq_zero_of_right {g : ℝ → ℝ} (hg : Continuous g) {e b : ℝ} (heb : e < b)
    (h : ∀ t, e < t → t < b → g t = 0) : g e = 0 := by
  have h1 : Tendsto g (𝓝[>] e) (𝓝 (g e)) := (hg.tendsto e).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[>] e) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT heb] with t ht using (h t ht.1 ht.2).symm
  exact tendsto_nhds_unique h1 h2

/-- A continuous function that vanishes just before a point vanishes there. -/
theorem eq_zero_of_left {g : ℝ → ℝ} (hg : Continuous g) {a e : ℝ} (hae : a < e)
    (h : ∀ t, a < t → t < e → g t = 0) : g e = 0 := by
  have := eq_zero_of_right (g := fun t => g (-t)) (hg.comp continuous_neg) (neg_lt_neg hae)
    fun t h1 h2 => h (-t) (by linarith) (by linarith)
  simpa using this

/-- Returns for which all assets are held at some parameter and no two assets have zero weight
and zero gap at the same positive parameter. -/
theorem exists_generic_returns (hn : 0 < n) (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) :
    ∃ mu : Fin n → ℚ, Function.Injective mu ∧ ∀ w : ℝ → Fin n → ℝ,
      (∀ t, IsOptimal C d mu t (w t)) →
      (∃ t₀, 0 < t₀ ∧ ∀ i, 0 < w t₀ i) ∧
      ∀ t, 0 < t → ∀ i j, w t i = 0 → gap C d mu t (w t) i = 0 → w t j = 0 →
        gap C d mu t (w t) j = 0 → i = j := by
  classical
  obtain ⟨N, -, -, hCN, hNC⟩ := exists_inverse hC
  let ι := {p : Finset (Fin n) × Fin n × Fin n // p.2.1 ≠ p.2.2 ∧ p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1}
  let b : Fin n → ℝ := fun k => 1 / d k
  let W : ι → Submodule ℝ (Fin n → ℝ) := fun p =>
    degenerateData (ℛ C) p.1.1 p.1.2.1 p.1.2.2 ⊔ Submodule.span ℝ {b}
  have hW : ∀ p, W p ≠ ⊤ := fun p =>
    degenerateData_sup_ne_top hC p.2.1 p.2.2.1 p.2.2.2 b
  let O : Set (Fin n → ℝ) := {a | ∀ i, 0 < (ℛ N *ᵥ a) i}
  have hO : IsOpen O := by
    have : O = ⋂ i, {a | 0 < (ℛ N *ᵥ a) i} := by
      ext a
      simp [O]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
    exact (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  have hOne : O.Nonempty := by
    refine ⟨ℛ C *ᵥ 1, fun i => ?_⟩
    rw [Matrix.mulVec_mulVec, hNC, Matrix.one_mulVec]
    exact one_pos
  obtain ⟨mu, hmu, hmuO, hmuW⟩ := exists_returns hd W hW hO hOne
  refine ⟨mu, hmu, fun w hw => ⟨?_, fun t ht i j hi gi hj gj => ?_⟩⟩
  · set x : Fin n → ℝ := ℛ N *ᵥ fun k => (mu k : ℝ) / d k with hx
    have hxs : IsStrictSol (ℛ C) (fun i => ((mu i : ℝ) + 0) / d i) Finset.univ x := by
      refine ⟨fun k _ => hmuO k, fun k hk => absurd (Finset.mem_univ k) hk, fun k _ => ?_,
        fun k hk => absurd (Finset.mem_univ k) hk⟩
      rw [hx, Matrix.mulVec_mulVec, hCN, Matrix.one_mulVec]
      beta_reduce
      rw [add_zero]
    have hm := hxs.mass_pos hd ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨v, hv, hvS⟩ := (hxs.eventually_isHeldSet hC hd rfl hm).self_of_nhds
    refine ⟨_, one_div_pos.2 hm, fun i => ?_⟩
    rw [isOptimal_unique hC hd (hw _) hv]
    exact (hvS i).1 (Finset.mem_univ i)
  · by_contra hij
    obtain ⟨u, hs, hg⟩ := (hw t).exists_sol hC hd ht
    let S : Finset (Fin n) := Finset.univ.filter fun k => 0 < w t k
    have hiS : i ∉ S := by simp [S, hi]
    have hjS : j ∉ S := by simp [S, hj]
    refine hmuW ⟨(S, i, j), hij, hiS, hjS⟩ ?_
    refine Submodule.mem_sup.2 ⟨fun k => ((mu k : ℝ) + u) / d k, ?_, (-u) • b,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b), ?_⟩
    · refine ⟨fun k => (d k : ℝ) * w t k / t, fun k hk => ?_, fun k hk => ?_⟩
      · have : w t k = 0 := by
          refine le_antisymm (not_lt.1 fun h => hk ?_) ((hw t).1.1 k)
          simpa [S] using h
        simp [this]
      · rw [← sub_eq_zero, hg]
        have : gap C d mu t (w t) k = 0 := by
          rcases hk with hk | rfl | rfl
          · have hk' : 0 < w t k := by simpa [S] using hk
            exact (mul_eq_zero.1 (((hw t).kkt hC hd).2 k)).resolve_left hk'.ne'
          · exact gi
          · exact gj
        rw [this, zero_div]
    · funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
      ring

/-- An asset with a strictly lower return than some other asset has zero weight at arbitrarily
large parameters. -/
theorem exists_absent_large (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {w : ℝ → Fin n → ℝ}
    (hw : ∀ t, IsOptimal C d mu t (w t)) {i l : Fin n} (hil : mu i < mu l) (t₀ : ℝ) :
    ∃ t, t₀ < t ∧ w t i = 0 := by
  let M : Fin n → ℝ := fun k => ∑ j, |scaledCov C d k j|
  have hM : ∀ t k, |((scaledCov C d) *ᵥ w t) k| ≤ M k := by
    intro t k
    simp only [Matrix.mulVec, dotProduct, M]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg ((hw t).1.1 j)]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    exact (Finset.single_le_sum (fun j _ => (hw t).1.1 j) (Finset.mem_univ j)).trans
      (hw t).1.2.le
  have hdiff : (0 : ℝ) < mu l - mu i := by
    rw [sub_pos]
    exact_mod_cast hil
  refine ⟨max t₀ ((M l + M i) / (mu l - mu i)) + 1, by
    linarith [le_max_left t₀ ((M l + M i) / (mu l - mu i))], ?_⟩
  set t := max t₀ ((M l + M i) / (mu l - mu i)) + 1 with ht
  have ht1 : (M l + M i) / (mu l - mu i) < t := by
    linarith [le_max_right t₀ ((M l + M i) / (mu l - mu i))]
  rw [div_lt_iff₀ hdiff] at ht1
  obtain ⟨h1, h2⟩ := (hw t).kkt hC hd
  by_contra hne
  have gi := (mul_eq_zero.1 (h2 i)).resolve_left hne
  have gl := h1 l
  rw [gap] at gi gl
  have b1 := abs_le.1 (hM t l)
  have b2 := abs_le.1 (hM t i)
  linarith [b1.2, b2.1]

/-- For positive definite `C` on at least one asset and positive rational scales, some
pairwise distinct rational returns have at least `2n - |T(C, D)|` sets of held assets that
persist on an open interval. -/
theorem exists_returns_count_ge (hn : 0 < n) (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) :
    ∃ mu : Fin n → ℚ, Function.Injective mu ∧
      2 * n - (tieSet C d).ncard ≤ heldSetCount C d mu := by
  classical
  obtain ⟨mu, hmu, hgen⟩ := exists_generic_returns hn hC hd
  refine ⟨mu, hmu, ?_⟩
  obtain ⟨w, hw⟩ := exists_path hn C d mu
  obtain ⟨⟨t₀, ht₀, hfull⟩, hdist⟩ := hgen w hw
  have hwc := continuous_path hC hd hw
  have hwi : ∀ i, Continuous fun t => w t i := fun i => (continuous_apply i).comp hwc
  have hw0 : ∀ i t, 0 ≤ w t i := fun i t => (hw t).1.1 i
  have hgpos : ∀ t i, 0 < w t i → gap C d mu t (w t) i = 0 := fun t i h =>
    (mul_eq_zero.1 (((hw t).kkt hC hd).2 i)).resolve_left h.ne'
  -- assets outside `T` enter at a positive parameter
  have henter : ∀ i : {i // i ∉ tieSet C d}, ∃ e, 0 < e ∧ e < t₀ ∧ w e i = 0 ∧
      gap C d mu e (w e) i = 0 ∧ ∀ t, e < t → t ≤ t₀ → 0 < w t i := by
    rintro ⟨i, hi⟩
    have hv : IsOptimal C d 0 0 (w 0) := isOptimal_zero_iff.1 (hw 0)
    have hg0 : 0 < gap C d mu 0 (w 0) i := by
      refine lt_of_le_of_ne (((hw 0).kkt hC hd).1 i) fun h => hi ?_
      rw [mem_tieSet_iff_gap hC hd hv, gap_zero, ← gap_zero (mu := mu)]
      exact h.symm
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < gap C d mu t (w t) i :=
      ((continuous_gap hwc i).continuousAt.eventually_const_lt hg0).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨t₁, h1, h2⟩ := (hev.and (Ioo_mem_nhdsGT ht₀)).exists
    have hz : w t₁ i = 0 := by
      by_contra hne
      exact h1.ne' (hgpos t₁ i (lt_of_le_of_ne (hw0 i t₁) (Ne.symm hne)))
    obtain ⟨e, e1, e2, e3, e4⟩ := exists_zero_left (hwi i) (hw0 i) h2.2 hz (hfull i)
    refine ⟨e, h2.1.trans_le e1, e2, e3, ?_, e4⟩
    exact eq_zero_of_right (continuous_gap hwc i) e2 fun t a1 a2 => hgpos t i (e4 t a1 a2.le)
  -- all assets except the one with the largest return leave
  obtain ⟨l, hl⟩ : ∃ l, ∀ i, mu i ≤ mu l := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finite.exists_max mu
  have hexit : ∀ i : {i // i ≠ l}, ∃ e, t₀ < e ∧ w e i = 0 ∧
      gap C d mu e (w e) i = 0 ∧ ∀ t, t₀ ≤ t → t < e → 0 < w t i := by
    rintro ⟨i, hi⟩
    have hil : mu i < mu l := lt_of_le_of_ne (hl i) fun h => hi (hmu h)
    obtain ⟨t₁, h1, h2⟩ := exists_absent_large hC hd hw hil t₀
    obtain ⟨e, e1, -, e3, e4⟩ := exists_zero_right (hwi i) (hw0 i) h1 (hfull i) h2
    refine ⟨e, e1, e3, ?_, e4⟩
    exact eq_zero_of_left (continuous_gap hwc i) e1 fun t a1 a2 => hgpos t i (e4 t a1.le a2)
  choose α α0 α1 α2 α3 α4 using henter
  choose β β1 β2 β3 β4 using hexit
  let ι := {i // i ∉ tieSet C d} ⊕ {i // i ≠ l}
  let q : ι → ℝ := Sum.elim α β
  have hq0 : ∀ s, 0 < q s := by
    rintro (i | i)
    · exact α0 i
    · exact ht₀.trans (β1 i)
  have hqinj : Function.Injective q := by
    rintro (i | i) (j | j) h
    · have h : α i = α j := h
      refine congrArg Sum.inl (Subtype.ext ?_)
      refine hdist (α i) (α0 i) _ _ (α2 i) (α3 i) ?_ ?_
      · rw [h]; exact α2 j
      · rw [h]; exact α3 j
    · have h : α i = β j := h
      linarith [α1 i, β1 j]
    · have h : β i = α j := h
      linarith [α1 j, β1 i]
    · have h : β i = β j := h
      refine congrArg Sum.inr (Subtype.ext ?_)
      refine hdist (β i) (ht₀.trans (β1 i)) _ _ (β2 i) (β3 i) ?_ ?_
      · rw [h]; exact β2 j
      · rw [h]; exact β3 j
  -- the set of held assets is not constant around such a parameter
  have hbreak : ∀ s t₁ t₂, t₁ < q s → q s < t₂ → ∀ S : Finset (Fin n),
      ¬ ∀ t ∈ Set.Ioo t₁ t₂, ∀ i, i ∈ S ↔ 0 < w t i := by
    rintro (i | i) t₁ t₂ h1 h2 S hS
    · have h1 : t₁ < α i := h1
      have h2 : α i < t₂ := h2
      have hno : (i : Fin n) ∉ S := fun h =>
        ((hS _ ⟨h1, h2⟩ i).1 h).ne' (α2 i)
      have hm : α i < min t₂ t₀ := lt_min h2 (α1 i)
      obtain ⟨r, r1, r2⟩ := exists_between hm
      refine hno ((hS r ⟨h1.trans r1, r2.trans_le (min_le_left _ _)⟩ i).2 ?_)
      exact α4 i r r1 (r2.le.trans (min_le_right _ _))
    · have h1 : t₁ < β i := h1
      have h2 : β i < t₂ := h2
      have hno : (i : Fin n) ∉ S := fun h =>
        ((hS _ ⟨h1, h2⟩ i).1 h).ne' (β2 i)
      have hm : max t₁ t₀ < β i := max_lt h1 (β1 i)
      obtain ⟨r, r1, r2⟩ := exists_between hm
      refine hno ((hS r ⟨(le_max_left _ _).trans_lt r1, r2.trans h2⟩ i).2 ?_)
      exact β4 i r ((le_max_right _ _).trans r1.le) r2
  choose R ε hε hR using exists_right_germ hC hd hw
  let p : Option ι → ℝ := fun s => s.elim 0 q
  have hp0 : ∀ s, 0 ≤ p s := by
    rintro (_ | s)
    · exact le_rfl
    · exact (hq0 s).le
  have hpinj : Function.Injective p := by
    rintro (_ | s) (_ | s') h
    · rfl
    · have h : 0 = q s' := h
      exact absurd h (hq0 s').ne
    · have h : q s = 0 := h
      exact absurd h (hq0 s).ne'
    · exact congrArg some (hqinj h)
  have hlt : ∀ s s', p s < p s' → R (p s) ≠ R (p s') := by
    intro s s' hss' heq
    obtain _ | s' := s'
    · exact absurd hss' (not_lt.2 (hp0 s))
    refine hbreak s' (p s) (p (some s') + ε (p (some s'))) hss'
      (lt_add_of_pos_right _ (hε _)) (R (p s)) fun t ht => ?_
    have m1 : p s < min t (p s + ε (p s)) := lt_min ht.1 (lt_add_of_pos_right _ (hε _))
    obtain ⟨r₁, a1, a2⟩ := exists_between m1
    have m2 : max t (p (some s')) < p (some s') + ε (p (some s')) :=
      max_lt ht.2 (lt_add_of_pos_right _ (hε _))
    obtain ⟨r₃, b1, b2⟩ := exists_between m2
    refine held_const_between hC hd (a2.trans_le (min_le_left _ _))
      ((le_max_left _ _).trans_lt b1) (hw r₁) (hw t) (hw r₃)
      (hR _ r₁ ⟨a1, a2.trans_le (min_le_right _ _)⟩) ?_
    rw [heq]
    exact hR _ r₃ ⟨(le_max_right _ _).trans_lt b1, b2⟩
  have hRinj : Function.Injective fun s => R (p s) := by
    intro s s' h
    by_contra hne
    rcases lt_or_gt_of_ne (hpinj.ne hne) with h1 | h1
    · exact hlt s s' h1 h
    · exact hlt s' s h1 h.symm
  have hsub : Set.range (fun s => R (p s)) ⊆ persistentHeldSets C d mu := by
    rintro _ ⟨s, rfl⟩
    exact ⟨p s, p s + ε (p s), hp0 s, lt_add_of_pos_right _ (hε _), fun t ht =>
      ⟨w t, hw t, hR _ t ht⟩⟩
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_range_of_injective hRinj] at hcard
  have c1 : Nat.card {i // i ∉ tieSet C d} = n - (tieSet C d).ncard := by
    have h1 := Set.ncard_add_ncard_compl (tieSet C d)
    have h2 : Nat.card {i // i ∉ tieSet C d} = (tieSet C d)ᶜ.ncard := rfl
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    lia
  have c2 : Nat.card {i // i ≠ l} = n - 1 := by
    have h1 := Set.ncard_add_ncard_compl ({l} : Set (Fin n))
    have h2 : Nat.card {i // i ≠ l} = ({l} : Set (Fin n))ᶜ.ncard := rfl
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton] at h1
    lia
  have c3 : Nat.card (Option ι) = (n - (tieSet C d).ncard) + (n - 1) + 1 := by
    rw [Finite.card_option, Nat.card_sum, c1, c2]
  have hTn : (tieSet C d).ncard ≤ n := by
    have := Set.ncard_le_ncard (Set.subset_univ (tieSet C d))
    simpa using this
  rw [heldSetCount]
  lia

end CovarianceBlocksPortfolioReentry
