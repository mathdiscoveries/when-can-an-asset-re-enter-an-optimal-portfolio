/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Ties

/-!
# The upper bound for the number of sets of held assets

Let `C` be a positive definite rational matrix on at least one asset whose components all have
type A or type B, and let the scales be positive rational numbers and the returns rational. For
`t > 0` add the number of assets held at some `s` with `0 < s ≤ t` to the number of assets held
at no `s ≥ t`. This sum determines the set of held assets along the path, and it lies between
`|T(C, D)|` and `2n - 1`.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {d mu : Fin n → ℚ}

/-- The real form of a rational matrix. -/
local notation:max "ℛ" C:max => Matrix.map C (fun q : ℚ => (q : ℝ))

/-- For positive definite `C` whose components all have type A or type B, and positive scales,
at most `2n - |T(C, D)|` sets of held assets persist on an open interval. The returns need not
be distinct here. -/
theorem heldSetCount_le (hn : 0 < n) (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i)
    (hK : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
    (mu : Fin n → ℚ) : heldSetCount C d mu ≤ 2 * n - (tieSet C d).ncard := by
  classical
  obtain ⟨w, hw⟩ := exists_path hn C d mu
  -- a parameter for each persistent set
  have hex : ∀ S ∈ persistentHeldSets C d mu, ∃ t : ℝ, 0 < t ∧ ∀ i, i ∈ S ↔ 0 < w t i := by
    rintro S ⟨a, b, ha, hab, h⟩
    obtain ⟨w', hw', hS⟩ := h ((a + b) / 2) ⟨by linarith, by linarith⟩
    refine ⟨(a + b) / 2, by linarith, ?_⟩
    rwa [isOptimal_unique hC hd hw' (hw _)] at hS
  choose! τ hτ0 hτ using hex
  let E : ℝ → Finset (Fin n) := fun t =>
    Finset.univ.filter fun i => ∃ s, 0 < s ∧ s ≤ t ∧ 0 < w s i
  let G : ℝ → Finset (Fin n) := fun t =>
    Finset.univ.filter fun i => ∀ s, t ≤ s → ¬ 0 < w s i
  have hE : ∀ t i, i ∈ E t ↔ ∃ s, 0 < s ∧ s ≤ t ∧ 0 < w s i := fun t i => by simp [E]
  have hG : ∀ t i, i ∈ G t ↔ ∀ s, t ≤ s → ¬ 0 < w s i := fun t i => by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
  -- an asset is held when it has been held before and is held again later
  have hheld : ∀ t, 0 < t → ∀ i, 0 < w t i ↔ i ∈ E t ∧ i ∉ G t := by
    intro t ht i
    rw [hE, hG]
    constructor
    · exact fun h => ⟨⟨t, ht, le_rfl, h⟩, fun h' => h' t le_rfl h⟩
    · rintro ⟨⟨s, hs0, hst, hs⟩, h'⟩
      push Not at h'
      obtain ⟨s', hs't, hs'⟩ := h'
      rcases hst.eq_or_lt with rfl | hst
      · exact hs
      rcases hs't.eq_or_lt with rfl | hs't
      · exact hs'
      exact held_between hC hd hK hs0 hst hs't (hw s) (hw t) (hw s') hs hs'
  have hEmono : ∀ t t', t ≤ t' → E t ⊆ E t' := by
    intro t t' htt' i hi
    rw [hE] at hi ⊢
    obtain ⟨s, h1, h2, h3⟩ := hi
    exact ⟨s, h1, h2.trans htt', h3⟩
  have hGmono : ∀ t t', t ≤ t' → G t ⊆ G t' := by
    intro t t' htt' i hi
    rw [hG] at hi ⊢
    exact fun s hs => hi s (htt'.trans hs)
  -- equal counts give equal sets
  have hdet : ∀ t t', 0 < t → t ≤ t' → (E t).card + (G t).card = (E t').card + (G t').card →
      ∀ i, 0 < w t i ↔ 0 < w t' i := by
    intro t t' ht htt' hcard i
    have h1 := Finset.card_le_card (hEmono t t' htt')
    have h2 := Finset.card_le_card (hGmono t t' htt')
    have e1 : E t = E t' := Finset.eq_of_subset_of_card_le (hEmono t t' htt') (by lia)
    have e2 : G t = G t' := Finset.eq_of_subset_of_card_le (hGmono t t' htt') (by lia)
    rw [hheld t ht, hheld t' (ht.trans_le htt'), e1, e2]
  have hTn : (tieSet C d).ncard ≤ n := by
    have := Set.ncard_le_ncard (Set.subset_univ (tieSet C d))
    simpa using this
  have hmain : (persistentHeldSets C d mu).ncard ≤
      ((Finset.Icc (tieSet C d).ncard (2 * n - 1) : Finset ℕ) : Set ℕ).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun S => (E (τ S)).card + (G (τ S)).card)
      (fun S hS => ?_) (fun S hS S' hS' h => ?_) (Finset.finite_toSet _)
    · have ht := hτ0 S hS
      rw [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · -- every asset of `T` has been held or is never held again
        have hsub : tieSet C d ⊆ ((E (τ S) ∪ G (τ S) : Finset (Fin n)) : Set (Fin n)) := by
          intro i hi
          rw [Finset.mem_coe, Finset.mem_union]
          by_cases hiG : i ∈ G (τ S)
          · exact Or.inr hiG
          · refine Or.inl ?_
            rw [hG] at hiG
            push Not at hiG
            obtain ⟨s, hs, hsi⟩ := hiG
            rw [hE]
            refine ⟨τ S, ht, le_rfl, ?_⟩
            rcases hs.eq_or_lt with h | h
            · rwa [h]
            · exact held_before hC hd hK ht h (hw _) (hw s) hi hsi
        have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        rw [Set.ncard_coe_finset] at h1
        exact h1.trans (Finset.card_union_le _ _)
      · have h1 : (E (τ S)).card ≤ n := by
          simpa using Finset.card_le_univ (E (τ S))
        have h2 : (G (τ S)).card < n := by
          obtain ⟨i, hi⟩ := (hw (τ S)).1.exists_pos
          have : G (τ S) ⊂ Finset.univ := by
            rw [Finset.ssubset_univ_iff]
            intro h
            have h3 : i ∈ G (τ S) := h ▸ Finset.mem_univ i
            exact (hG _ _).1 h3 _ le_rfl hi
          simpa using Finset.card_lt_card this
        lia
    · ext i
      rw [hτ S hS, hτ S' hS']
      rcases le_total (τ S) (τ S') with hle | hle
      · exact hdet _ _ (hτ0 S hS) hle h i
      · exact (hdet _ _ (hτ0 S' hS') hle h.symm i).symm
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hmain
  rw [heldSetCount]
  lia

end CovarianceBlocksPortfolioReentry
