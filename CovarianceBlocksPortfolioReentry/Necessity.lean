/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Blocks
public import CovarianceBlocksPortfolioReentry.Generic

/-!
# Excluded components force re-entry

Let `C` be a rational matrix whose real form is positive definite. If elimination of a set `S` of
assets leaves a negative entry between two distinct assets `i` and `j` outside `S`, and the
regression of `i` on `S` has a positive coefficient, then `i` leaves and comes back for some
positive rational scales and pairwise distinct rational returns. Every component of neither
type contains such a configuration.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix Filter Topology

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ}

/-- The real form of a rational matrix. -/
local notation:max "ℛ" C:max => Matrix.map C (fun q : ℚ => (q : ℝ))

/-- A pairing in which one factor vanishes on `S` and the other outside `S` and `i`. -/
theorem sum_eq_at {S : Finset (Fin n)} {i : Fin n} {F H : Fin n → ℝ}
    (hF : ∀ k, k ∉ S → k ≠ i → F k = 0) (hH : ∀ k ∈ S, H k = 0) :
    ∑ k, F k * H k = F i * H i := by
  refine Finset.sum_eq_single i (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ i) h
  by_cases hkS : k ∈ S
  · rw [hH k hkS, mul_zero]
  · rw [hF k hkS hk, zero_mul]

/-- A bound that makes a small step harmless. -/
theorem small_step {M c : ℝ} (hM : |c| ≤ M) : 0 < 1 + 1 / (1 + M) * c := by
  have hM0 : 0 ≤ M := (abs_nonneg c).trans hM
  have h1 : 0 < 1 + M := by linarith
  have h2 : 1 + 1 / (1 + M) * c = (1 + M + c) / (1 + M) := by
    field_simp
  rw [h2]
  exact div_pos (by linarith [neg_abs_le c]) h1

/-- The construction of re-entry. The vector `F` is the unit vector of `i` minus the regression
of `i` on `S`, and `F'` is the same for `j`. -/
theorem exists_reentry_of_elimination (hC : (ℛ C).PosDef) {S : Finset (Fin n)} {i j : Fin n}
    (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) {F F' : Fin n → ℝ}
    (Fi : F i = 1) (F0 : ∀ k, k ∉ S → k ≠ i → F k = 0) (FS : ∀ k ∈ S, (ℛ C *ᵥ F) k = 0)
    (Fj' : F' j = 1) (F0' : ∀ k, k ∉ S → k ≠ j → F' k = 0)
    (FS' : ∀ k ∈ S, (ℛ C *ᵥ F') k = 0)
    (hneg : (ℛ C *ᵥ F) j < 0) (hreg : ∃ k ∈ S, F k < 0) :
    ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧ ReEnters C d mu i := by
  classical
  -- the entries of the matrix that remains after elimination
  set α := (ℛ C *ᵥ F) i with hα
  set β := (ℛ C *ᵥ F') j with hβ
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = -(ℛ C *ᵥ F) j := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by linarith
  have hFj : (ℛ C *ᵥ F) j = -γ := by linarith
  have hFi' : (ℛ C *ᵥ F') i = -γ := by
    have h := bilin_comm hC F F'
    rw [sum_eq_at F0 FS', sum_eq_at F0' FS, Fi, Fj', one_mul, one_mul, hFj] at h
    exact h
  have hα0 : 0 < α := by
    by_contra h
    have h1 : ∑ k, F k * (ℛ C *ᵥ F) k ≤ 0 := by
      rw [sum_eq_at F0 FS, Fi, one_mul]
      exact not_lt.1 h
    have := congrFun (eq_zero_of_quad hC h1) i
    simp [Fi] at this
  have hdisc : 0 < α * β - γ ^ 2 := by
    by_contra h
    have h2 : ∀ k, (ℛ C *ᵥ (γ • F + α • F')) k =
        γ * (ℛ C *ᵥ F) k + α * (ℛ C *ᵥ F') k := fun k => by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ k, (γ • F + α • F') k * (ℛ C *ᵥ (γ • F + α • F')) k ≤ 0 := by
      have e : ∑ k, (γ • F + α • F') k * (ℛ C *ᵥ (γ • F + α • F')) k =
          γ * ∑ k, F k * (ℛ C *ᵥ (γ • F + α • F')) k +
            α * ∑ k, F' k * (ℛ C *ᵥ (γ • F + α • F')) k := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hS : ∀ k ∈ S, (ℛ C *ᵥ (γ • F + α • F')) k = 0 := fun k hk => by
        rw [h2, FS k hk, FS' k hk, mul_zero, mul_zero, add_zero]
      rw [e, sum_eq_at F0 hS, sum_eq_at F0' hS, h2, h2, Fi, Fj', hFi', hFj, ← hα, ← hβ]
      nlinarith
    have h3 := congrFun (eq_zero_of_quad hC h1) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F0 j hj (Ne.symm hij), Fj', mul_zero,
      mul_one, zero_add, Pi.zero_apply] at h3
    exact hα0.ne' h3
  have hβ0 : 0 < β := by
    by_contra h
    nlinarith [mul_nonneg hα0.le (neg_nonneg.2 (not_lt.1 h)), sq_nonneg γ]
  -- the direction on `S`
  obtain ⟨k₀, hk₀, hFk₀⟩ := hreg
  obtain ⟨B, hB⟩ := exists_rat_gt (max 0 ((∑ k ∈ S.erase k₀, F k) / (-F k₀)))
  have hB0 : (0 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have hB1 : (∑ k ∈ S.erase k₀, F k) < B * (-F k₀) := by
    rw [← div_lt_iff₀ (by linarith)]
    exact (le_max_right _ _).trans_lt hB
  let bS : Fin n → ℚ := fun k => if k = k₀ then B else 1
  obtain ⟨G, hG⟩ := exists_solve hC S
  set s : Fin n → ℝ := G fun k => (bS k : ℝ) with hs
  have s0 : ∀ k, k ∉ S → s k = 0 := (hG _).1
  have sS : ∀ k ∈ S, (ℛ C *ᵥ s) k = bS k := (hG _).2
  set pi := (ℛ C *ᵥ s) i with hpi
  set pj := (ℛ C *ᵥ s) j with hpj
  have hpi0 : 0 < pi := by
    have h1 := bilin_comm hC F s
    have h2 : ∑ k, s k * (ℛ C *ᵥ F) k = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ S
      · rw [FS k hk, mul_zero]
      · rw [s0 k hk, zero_mul]
    have h3 : ∑ k, F k * (ℛ C *ᵥ s) k = ∑ k ∈ insert i S, F k * (ℛ C *ᵥ s) k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      rw [Finset.mem_insert, not_or] at hk
      rw [F0 k hk.2 hk.1, zero_mul]
    have h4 : ∑ k ∈ S, F k * (ℛ C *ᵥ s) k = F k₀ * B + ∑ k ∈ S.erase k₀, F k := by
      rw [← Finset.add_sum_erase S _ hk₀, sS k₀ hk₀]
      congr 1
      · simp [bS]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [sS k (Finset.mem_of_mem_erase hk)]
        simp [bS, Finset.ne_of_mem_erase hk]
    rw [h2, h3, Finset.sum_insert hi, h4, Fi, one_mul, ← hpi] at h1
    linarith
  obtain ⟨bi, hbi0, hbi1⟩ := exists_rat_btwn hpi0
  obtain ⟨bj, hbj⟩ := exists_rat_gt (max 0 (pj + β * (pi - bi) / γ))
  have hbj0 : (0 : ℝ) < bj := (le_max_left _ _).trans_lt hbj
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = pi - bi := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = bj - pj := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  have he1 : β * δ < e * γ := by
    have h1 : pj + β * (pi - bi) / γ < bj := (le_max_right _ _).trans_lt hbj
    rw [← div_lt_iff₀ hγ0, hδ, he]
    linarith
  have he2 : γ * δ < α * e := by
    have h1 : γ * (γ * δ) < γ * (α * e) := by nlinarith
    exact lt_of_mul_lt_mul_left h1 hγ0.le
  -- the weights of the line
  let b : Fin n → ℚ := fun k => if k = i then bi else if k = j then bj else if k ∈ S then bS k else 1
  have b_i : b i = bi := by simp [b]
  have b_j : b j = bj := by simp [b, Ne.symm hij]
  have b_S : ∀ k ∈ S, b k = bS k := fun k hk => by
    have h1 : k ≠ i := fun h => hi (h ▸ hk)
    have h2 : k ≠ j := fun h => hj (h ▸ hk)
    simp [b, h1, h2, hk]
  have hb : ∀ k, 0 < b k := by
    intro k
    simp only [b, bS]
    split_ifs
    · exact_mod_cast hbi0
    · exact_mod_cast hbj0
    · exact_mod_cast hB0
    · exact one_pos
    · exact one_pos
  let d : Fin n → ℚ := fun k => 1 / b k
  have hd : ∀ k, 0 < d k := fun k => one_div_pos.2 (hb k)
  -- the solution at the centre
  let z : Fin n → ℝ := fun k => if k ∈ S then 1 else 0
  have zS : ∀ k ∈ S, z k = 1 := fun k hk => by simp [z, hk]
  have z0 : ∀ k, k ∉ S → z k = 0 := fun k hk => by simp [z, hk]
  let a₀ : Fin n → ℝ := fun k =>
    if k ∈ S ∨ k = i ∨ k = j then (ℛ C *ᵥ z) k else (ℛ C *ᵥ z) k - 1
  have a1 : ∀ k, (k ∈ S ∨ k = i ∨ k = j) → a₀ k = (ℛ C *ᵥ z) k := fun k hk => by
    simp only [a₀, ite_eq_left hk]
  have a2 : ∀ k, ¬(k ∈ S ∨ k = i ∨ k = j) → a₀ k = (ℛ C *ᵥ z) k - 1 := fun k hk => by
    simp only [a₀, ite_eq_right hk]
  -- the two directions
  set l := (γ * e - β * δ) / (α * β - γ ^ 2) with hl
  set r := (α * e - γ * δ) / (α * β - γ ^ 2) with hr
  have hl0 : 0 < l := div_pos (by linarith) hdisc
  have hr0 : 0 < r := div_pos (by linarith) hdisc
  have e1 : l * α - r * γ = -δ := by
    rw [hl, hr, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hdisc.ne']
    ring
  have e2 : -(l * γ) + r * β = e := by
    rw [hl, hr, div_mul_eq_mul_div, div_mul_eq_mul_div, ← neg_div, ← add_div,
      div_eq_iff hdisc.ne']
    ring
  let v : Fin n → ℝ := s + l • F + r • F'
  let v' : Fin n → ℝ := (δ / α) • F - s
  have hv : ∀ k, (ℛ C *ᵥ v) k = (ℛ C *ᵥ s) k + l * (ℛ C *ᵥ F) k + r * (ℛ C *ᵥ F') k := by
    intro k
    simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have hv' : ∀ k, (ℛ C *ᵥ v') k = δ / α * (ℛ C *ᵥ F) k - (ℛ C *ᵥ s) k := by
    intro k
    simp only [v', Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  let M : ℝ := ∑ k, (|v k| + |v' k| + |(ℛ C *ᵥ v) k - b k| + |(ℛ C *ᵥ v') k + b k|)
  have hM : ∀ k, |v k| + |v' k| + |(ℛ C *ᵥ v) k - b k| + |(ℛ C *ᵥ v') k + b k| ≤ M := fun k =>
    Finset.single_le_sum
      (f := fun k => |v k| + |v' k| + |(ℛ C *ᵥ v) k - b k| + |(ℛ C *ᵥ v') k + b k|)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  set η := 1 / (1 + M) with hη
  have hη0 : 0 < η := one_div_pos.2 (by linarith)
  have m1 : ∀ k, 0 < 1 + η * v k := fun k => small_step (by
    linarith [hM k, abs_nonneg (v' k), abs_nonneg ((ℛ C *ᵥ v) k - b k),
      abs_nonneg ((ℛ C *ᵥ v') k + b k)])
  have m2 : ∀ k, 0 < 1 + η * v' k := fun k => small_step (by
    linarith [hM k, abs_nonneg (v k), abs_nonneg ((ℛ C *ᵥ v) k - b k),
      abs_nonneg ((ℛ C *ᵥ v') k + b k)])
  have m3 : ∀ k, 0 < 1 + η * ((ℛ C *ᵥ v) k - b k) := fun k => small_step (by
    linarith [hM k, abs_nonneg (v k), abs_nonneg (v' k), abs_nonneg ((ℛ C *ᵥ v') k + b k)])
  have m4 : ∀ k, 0 < 1 + η * ((ℛ C *ᵥ v') k + b k) := fun k => small_step (by
    linarith [hM k, abs_nonneg (v k), abs_nonneg (v' k), abs_nonneg ((ℛ C *ᵥ v) k - b k)])
  have hstep : ∀ (y : Fin n → ℝ) (k : Fin n),
      (ℛ C *ᵥ (z + η • y)) k = (ℛ C *ᵥ z) k + η * (ℛ C *ᵥ y) k := by
    intro y k
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- the solution to the right of the centre
  have sol1 : IsStrictSol (ℛ C) (fun k => a₀ k + η * b k) (insert i (insert j S))
      (z + η • v) := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [z0 k hi, zero_add]
        refine mul_pos hη0 ?_
        simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, s0 k hi, Fi, F0' k hi hij]
        linarith
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [z0 k hj, zero_add]
        refine mul_pos hη0 ?_
        simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, s0 k hj, Fj',
          F0 k hj (Ne.symm hij)]
        linarith
      · rw [zS k hk]
        exact m1 k
    · simp only [Finset.mem_insert, not_or] at hk
      simp [v, z0 k hk.2.2, s0 k hk.2.2, F0 k hk.2.2 hk.1, F0' k hk.2.2 hk.2.1]
    · rw [hstep, hv]
      beta_reduce
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [a1 k (Or.inr (Or.inl rfl)), b_i, hFi', ← hα, ← hpi]
        have : pi + l * α + r * -γ = bi := by linarith
        rw [this]
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [a1 k (Or.inr (Or.inr rfl)), b_j, hFj, ← hβ, ← hpj]
        have : pj + l * -γ + r * β = bj := by linarith
        rw [this]
      · rw [a1 k (Or.inl hk), b_S k hk, sS k hk, FS k hk, FS' k hk]
        ring
    · simp only [Finset.mem_insert, not_or] at hk
      rw [hstep]
      beta_reduce
      rw [a2 k (by tauto)]
      linarith [m3 k]
  -- the solution to the left of the centre
  have sol3 : IsStrictSol (ℛ C) (fun k => a₀ k + (-η) * b k) (insert i S) (z + η • v') := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [z0 k hi, zero_add]
        refine mul_pos hη0 ?_
        simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, s0 k hi, Fi]
        have := div_pos hδ0 hα0
        linarith
      · rw [zS k hk]
        exact m2 k
    · simp only [Finset.mem_insert, not_or] at hk
      simp [v', z0 k hk.2, s0 k hk.2, F0 k hk.2 hk.1]
    · rw [hstep, hv']
      beta_reduce
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [a1 k (Or.inr (Or.inl rfl)), b_i, ← hα, ← hpi, div_mul_cancel₀ _ hα0.ne', hδ]
        ring
      · rw [a1 k (Or.inl hk), b_S k hk, sS k hk, FS k hk]
        ring
    · simp only [Finset.mem_insert, not_or] at hk
      rw [hstep]
      beta_reduce
      by_cases hkj : k = j
      · rw [hkj, hv', a1 j (Or.inr (Or.inr rfl)), b_j, hFj, ← hpj]
        have h1 : 0 < e - δ / α * γ := by
          have : e - δ / α * γ = (α * e - γ * δ) / α := by
            field_simp
          rw [this]
          exact div_pos (by linarith) hα0
        nlinarith [mul_pos hη0 h1]
      · rw [a2 k (by tauto)]
        linarith [m4 k]
  -- both persist when the data move
  have hshift : ∀ c : ℝ, Continuous fun (a : Fin n → ℝ) => fun k => a k + c * b k := fun c =>
    continuous_pi fun k => (continuous_apply k).add continuous_const
  have ev1 := ((hshift η).tendsto a₀).eventually (sol1.eventually hC)
  have ev3 := ((hshift (-η)).tendsto a₀).eventually (sol3.eventually hC)
  have ev := (ev1.and ev3).eventually_nhds
  have hpert : Continuous fun ε : ℝ => fun k => if k = i ∨ k = j then a₀ k - ε else a₀ k := by
    refine continuous_pi fun k => ?_
    by_cases hk : k = i ∨ k = j
    · simp only [hk, ite_true]
      fun_prop
    · simp only [hk, ite_false]
      fun_prop
  have hp0 : (fun k => if k = i ∨ k = j then a₀ k - 0 else a₀ k) = a₀ := by
    funext k
    simp
  have ev' := (hpert.tendsto 0).eventually (hp0.symm ▸ ev)
  obtain ⟨ε, hε, hε0⟩ :=
    ((ev'.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hε0 : 0 < ε := hε0
  -- the solution at the centre is strict after the perturbation
  have sol2 : IsStrictSol (ℛ C) (fun k => if k = i ∨ k = j then a₀ k - ε else a₀ k) S z := by
    refine ⟨fun k hk => by rw [zS k hk]; exact one_pos, z0, fun k hk => ?_, fun k hk => ?_⟩
    · have h1 : k ≠ i := fun h => hi (h ▸ hk)
      have h2 : k ≠ j := fun h => hj (h ▸ hk)
      simp only [h1, h2, or_self, ite_false]
      exact (a1 k (Or.inl hk)).symm
    · by_cases hk2 : k = i ∨ k = j
      · simp only [hk2, ite_true]
        rw [a1 k (Or.inr hk2)]
        linarith
      · simp only [hk2, ite_false]
        rw [a2 k (by tauto)]
        linarith
  obtain ⟨O, hOsub, hO, hOmem⟩ := eventually_nhds_iff.1 (hε.and (sol2.eventually hC))
  obtain ⟨mu, hmu, hmuO, -⟩ := exists_returns hd (fun k : Empty => k.elim) (fun k => k.elim) hO
    ⟨_, hOmem⟩
  obtain ⟨⟨⟨x₁, hx₁⟩, ⟨x₃, hx₃⟩⟩, ⟨x₂, hx₂⟩⟩ := hOsub _ hmuO
  have hline : ∀ u : ℝ, (fun k => (mu k : ℝ) / d k + u * b k) =
      fun k => ((mu k : ℝ) + u) / d k := by
    intro u
    funext k
    have : (b k : ℝ) ≠ 0 := by exact_mod_cast (hb k).ne'
    simp only [d]
    push_cast
    field_simp
  have hline0 : (fun k => (mu k : ℝ) / d k) = fun k => ((mu k : ℝ) + 0) / d k := by
    funext k
    rw [add_zero]
  rw [hline] at hx₁ hx₃
  rw [hline0] at hx₂
  have hSne : S.Nonempty := ⟨k₀, hk₀⟩
  have i₁ : 0 < x₁ i := hx₁.1 i (Finset.mem_insert_self _ _)
  have i₂ : x₂ i = 0 := hx₂.2.1 i hi
  have i₃ : 0 < x₃ i := hx₃.1 i (Finset.mem_insert_self _ _)
  have p₁ := hx₁.mass_pos hd (Finset.insert_nonempty _ _)
  have p₂ := hx₂.mass_pos hd hSne
  have p₃ := hx₃.mass_pos hd (Finset.insert_nonempty _ _)
  have o₁ := mass_lt_of_param_lt hC hx₂.isSol hx₁.isSol hη0 (fun h => by
    rw [h] at i₂
    exact i₁.ne' i₂)
  have o₂ := mass_lt_of_param_lt hC hx₃.isSol hx₂.isSol (neg_lt_zero.2 hη0) (fun h => by
    rw [h] at i₃
    exact i₃.ne' i₂)
  refine ⟨d, mu, hd, hmu, ?_⟩
  exact reEnters_of_eventually (one_div_pos.2 p₁) (one_div_lt_one_div_of_lt p₂ o₁)
    (one_div_lt_one_div_of_lt p₃ o₂) (hx₁.eventually_isHeldSet hC hd rfl p₁)
    (hx₂.eventually_isHeldSet hC hd rfl p₂) (hx₃.eventually_isHeldSet hC hd rfl p₃)
    (Finset.mem_insert_self _ _) hi (Finset.mem_insert_self _ _)

/-- Elimination of a single asset `k`. -/
theorem exists_reentry_of_pair (hC : (ℛ C).PosDef) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (h1 : 0 < C i k) (h2 : C i j - C i k * C k j / C k k < 0) :
    ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧ ReEnters C d mu i := by
  have hkk : (0 : ℝ) < C k k := by simpa using hC.diag_pos (i := k)
  have hform : ∀ a m, (ℛ C *ᵥ (Pi.single a 1 - ((C k a : ℝ) / C k k) • Pi.single k 1)) m =
      C m a - (C k a : ℝ) / C k k * C m k := by
    intro a m
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp
  have hzero : ∀ a, ∀ m ∈ ({k} : Finset (Fin n)),
      (ℛ C *ᵥ (Pi.single a 1 - ((C k a : ℝ) / C k k) • Pi.single k 1)) m = 0 := by
    intro a m hm
    rw [Finset.mem_singleton.1 hm, hform, div_mul_cancel₀ _ hkk.ne', sub_self]
  have hoff : ∀ a, ∀ m, m ∉ ({k} : Finset (Fin n)) → m ≠ a →
      (Pi.single a 1 - ((C k a : ℝ) / C k k) • Pi.single k 1 : Fin n → ℝ) m = 0 := by
    intro a m hm hma
    have hmk : m ≠ k := fun h => hm (Finset.mem_singleton.2 h)
    simp [Pi.single_eq_of_ne hma, Pi.single_eq_of_ne hmk]
  refine exists_reentry_of_elimination hC (S := {k}) hij (by simpa using hik)
    (by simpa using hjk) ?_ (hoff i) (hzero i) ?_ (hoff j) (hzero j) ?_
    ⟨k, Finset.mem_singleton_self k, ?_⟩
  · simp [Pi.single_eq_of_ne hik]
  · simp [Pi.single_eq_of_ne hjk]
  · rw [hform, rat_symm hC j i, rat_symm hC k i, rat_symm hC j k]
    have : ((C i j - C i k * C k j / C k k : ℚ) : ℝ) < 0 := by exact_mod_cast h2
    push_cast at this
    have e : (C i j : ℝ) - C i k / C k k * C k j = C i j - C i k * C k j / C k k := by ring
    rw [e]
    exact this
  · have : (0 : ℝ) < C k i := by
      rw [rat_symm hC k i]
      exact_mod_cast h1
    simp [Pi.single_eq_of_ne (Ne.symm hik)]
    exact div_pos this hkk

/-- A component with a positive and a negative covariance gives re-entry. -/
theorem exists_reentry_of_mixed (hC : (ℛ C).PosDef) (K : (covGraph C).ConnectedComponent)
    {a b c e : Fin n} (ha : a ∈ K.supp) (hab : a ≠ b) (hpos : 0 < C a b)
    (hc : c ∈ K.supp) (hneg : C c e < 0) :
    ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧ ∃ i, ReEnters C d mu i := by
  -- some asset has both a positive and a negative covariance
  obtain ⟨i, k, j, hik, hk, hj⟩ : ∃ i k j, i ≠ k ∧ 0 < C i k ∧ C i j < 0 := by
    by_contra hno
    push Not at hno
    have hsub : K.supp ⊆ {v | ∃ l, v ≠ l ∧ 0 < C v l} := by
      refine supp_subset_of_closed ha ⟨b, hab, hpos⟩ ?_
      rintro v ⟨l, hvl, hl⟩ w hvw
      obtain ⟨h1, h2⟩ := (covGraph_adj_iff hC).1 hvw
      refine ⟨v, h1.symm, ?_⟩
      rw [rat_symm hC w v]
      exact lt_of_le_of_ne (hno v l w hvl hl) (Ne.symm h2)
    obtain ⟨l, hcl, hl⟩ := hsub hc
    exact absurd hneg (not_lt.2 (hno c l e hcl hl))
  have hdiag : ∀ m, 0 < C m m := fun m => by
    have := hC.diag_pos (i := m)
    simpa using this
  have hij : i ≠ j := by
    rintro rfl
    exact absurd (hdiag i) (not_lt.2 hj.le)
  have hjk : j ≠ k := by
    rintro rfl
    exact lt_asymm hk hj
  by_cases h1 : C i j - C i k * C k j / C k k < 0
  · obtain ⟨d, mu, h⟩ := exists_reentry_of_pair hC hij hik hjk hk h1
    exact ⟨d, mu, h.1, h.2.1, i, h.2.2⟩
  · have h2 : C k j - C k i * C i j / C i i < 0 := by
      -- positive definiteness on the two assets `i` and `k`
      have hdet : C i k ^ 2 < C i i * C k k := by
        have hv : (Pi.single i (C k i : ℝ) - Pi.single k (C i i : ℝ) : Fin n → ℝ) ≠ 0 := by
          intro h
          have := congrFun h k
          simp only [Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hik), Pi.single_eq_same,
            Pi.zero_apply, zero_sub, neg_eq_zero] at this
          exact (hdiag i).ne' (by exact_mod_cast this)
        have h3 := hC.dotProduct_mulVec_pos hv
        rw [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct] at h3
        simp only [single_dotProduct, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
          Matrix.map_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h3
        have h4 : 0 < C k i * (C i i * C k i) - C i i * (C k i * C k i) -
            (C k i * (C i k * C i i) - C i i * (C k k * C i i)) := by exact_mod_cast h3
        rw [rat_symm hC k i] at h4
        have h5 : 0 < C i i * (C i i * C k k - C i k ^ 2) := by nlinarith
        have := (mul_pos_iff_of_pos_left (hdiag i)).1 h5
        linarith
      rw [not_lt] at h1
      rw [rat_symm hC k i]
      have h4 : C i k * C k j ≤ C i j * C k k := by
        have : C i k * C k j / C k k ≤ C i j := by linarith
        rwa [div_le_iff₀ (hdiag k)] at this
      have h5 : C k j - C i k * C i j / C i i = (C k j * C i i - C i k * C i j) / C i i := by
        have := (hdiag i).ne'
        field_simp
      rw [h5]
      refine div_neg_of_neg_of_pos ?_ (hdiag i)
      have h6 : C i k * (C k j * C i i - C i k * C i j) < 0 := by
        nlinarith [mul_le_mul_of_nonneg_right h4 (hdiag i).le,
          mul_pos (neg_pos.2 hj) (sub_pos.2 hdet)]
      by_contra h7
      exact absurd h6 (not_lt.2 (mul_nonneg hk.le (not_lt.1 h7)))
    have hk' : 0 < C k i := by
      rw [rat_symm hC k i]
      exact hk
    obtain ⟨d, mu, h⟩ := exists_reentry_of_pair hC (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij)
      hk' h2
    exact ⟨d, mu, h.1, h.2.1, k, h.2.2⟩

/-- The unit vector of `i` minus its regression on `S`. -/
theorem exists_residual (hC : (ℛ C).PosDef) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    ∃ F : Fin n → ℝ, F i = 1 ∧ (∀ k, k ∉ S → k ≠ i → F k = 0) ∧
      ∀ k ∈ S, (ℛ C *ᵥ F) k = 0 := by
  obtain ⟨G, hG⟩ := exists_solve hC S
  refine ⟨Pi.single i 1 - G (ℛ C *ᵥ Pi.single i 1), ?_, fun k hk hki => ?_, fun k hk => ?_⟩
  · simp [(hG _).1 i hi]
  · simp [(hG _).1 k hk, Pi.single_eq_of_ne hki]
  · rw [Matrix.mulVec_sub, Pi.sub_apply, (hG _).2 k hk, sub_self]

/-- A nonnegative component whose inverse has a positive entry off the diagonal gives
re-entry. -/
theorem exists_reentry_of_inverse_pos (hC : (ℛ C).PosDef) {N : Matrix (Fin n) (Fin n) ℚ}
    (hN : C * N = 1) {i j : Fin n} (hij : i ≠ j) (hCij : ∀ k, 0 ≤ C j k) (hNij : 0 < N i j) :
    ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧ ReEnters C d mu i := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun k => k ≠ i ∧ k ≠ j with hS
  have hi : i ∉ S := by simp [hS]
  have hj : j ∉ S := by simp [hS]
  have hout : ∀ k, k ∉ S → k ≠ i → k = j := by
    intro k hk hki
    by_contra hkj
    exact hk (by simp [hS, hki, hkj])
  obtain ⟨F, Fi, F0, FS⟩ := exists_residual hC hi
  obtain ⟨F', Fj', F0', FS'⟩ := exists_residual hC hj
  have hFj : F j = 0 := F0 j hj (Ne.symm hij)
  -- the column of the inverse
  set v : Fin n → ℝ := fun k => (N k j : ℝ) with hv
  have hAv : ℛ C *ᵥ v = Pi.single j 1 := by
    funext k
    have h1 : (ℛ C *ᵥ v) k = (((C * N) k j : ℚ) : ℝ) := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hv]
    rw [h1, hN, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> simp
  have hvi : 0 < v i := by
    change (0 : ℝ) < (N i j : ℝ)
    exact_mod_cast hNij
  have hvj : 0 < v j := by
    have h1 : ∑ k, v k * (ℛ C *ᵥ v) k = v j := by
      rw [hAv]
      simp [Pi.single_apply]
    by_contra h
    have h2 := congrFun (eq_zero_of_quad hC (h1.trans_le (not_lt.1 h))) i
    exact hvi.ne' h2
  have hFF : 0 < (ℛ C *ᵥ F) i := by
    by_contra h
    have h1 : ∑ k, F k * (ℛ C *ᵥ F) k ≤ 0 := by
      rw [sum_eq_at F0 FS, Fi, one_mul]
      exact not_lt.1 h
    have := congrFun (eq_zero_of_quad hC h1) i
    simp [Fi] at this
  have hneg : (ℛ C *ᵥ F) j < 0 := by
    have h1 := bilin_comm hC F v
    have h2 : ∑ k, F k * (ℛ C *ᵥ v) k = 0 := by
      rw [hAv]
      simp [Pi.single_apply, hFj]
    have h3 : ∑ k, v k * (ℛ C *ᵥ F) k = v i * (ℛ C *ᵥ F) i + v j * (ℛ C *ᵥ F) j := by
      rw [← Finset.sum_pair (f := fun k => v k * (ℛ C *ᵥ F) k) hij]
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [FS k (by simp [hS, hk.1, hk.2]), mul_zero]
    rw [h2, h3] at h1
    have h4 := mul_pos hvi hFF
    have h5 : v j * (ℛ C *ᵥ F) j < 0 := by linarith
    by_contra h6
    exact absurd h5 (not_lt.2 (mul_nonneg hvj.le (not_lt.1 h6)))
  refine exists_reentry_of_elimination hC hij hi hj Fi F0 FS Fj' F0' FS' hneg ?_
  by_contra hno
  push Not at hno
  refine absurd hneg (not_lt.2 ?_)
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ ?_
  · simpa using hCij k
  · by_cases hk : k ∈ S
    · exact hno k hk
    · by_cases hki : k = i
      · rw [hki, Fi]
        exact zero_le_one
      · exact (F0 k hk hki).ge

/-- For a positive definite rational matrix `C`, if some connected component has neither type A
nor type B, then for some positive rational scales and pairwise distinct rational returns some
asset leaves and comes back. -/
theorem exists_reentry (hC : (ℛ C).PosDef)
    (hK : ¬ ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp) :
    ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧ ∃ i, ReEnters C d mu i := by
  push Not at hK
  obtain ⟨K, hA, hB⟩ := hK
  obtain ⟨N, hN, -, -, -⟩ := exists_inverse hC
  rw [typeA_supp_iff hC hN K] at hA
  have hdiag : ∀ m, 0 < C m m := fun m => by
    have := hC.diag_pos (i := m)
    simpa using this
  by_cases hneg : ∃ c ∈ K.supp, ∃ e ∈ K.supp, C c e < 0
  · obtain ⟨c, hc, e, he, hce⟩ := hneg
    have hce' : c ≠ e := by
      rintro rfl
      exact absurd (hdiag c) (not_lt.2 hce.le)
    by_cases hpos : ∃ a ∈ K.supp, ∃ b ∈ K.supp, a ≠ b ∧ 0 < C a b
    · obtain ⟨a, ha, b, -, hab, hp⟩ := hpos
      exact exists_reentry_of_mixed hC K ha hab hp hc hce
    · push Not at hpos
      exact absurd ⟨⟨c, hc, e, he, hce'⟩, fun i j hij =>
        hpos i i.2 j j.2 fun h => hij (Subtype.ext h)⟩ hB
  · push Not at hneg
    have hno : ¬ ∀ i ∈ K.supp, ∀ j ∈ K.supp, i ≠ j → N i j ≤ 0 := fun h => hA ⟨hneg, h⟩
    push Not at hno
    obtain ⟨i, hi, j, hj, hij, hNij⟩ := hno
    obtain ⟨d, mu, h1, h2, h3⟩ := exists_reentry_of_inverse_pos hC hN hij (fun k => by
      by_cases hk : k ∈ K.supp
      · exact hneg j hj k hk
      · exact (comp_zero hC K hj hk).ge) hNij
    exact ⟨d, mu, h1, h2, i, h3⟩

end CovarianceBlocksPortfolioReentry
