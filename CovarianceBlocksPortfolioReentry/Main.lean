/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Attain
public import CovarianceBlocksPortfolioReentry.Count
public import CovarianceBlocksPortfolioReentry.Family
public import CovarianceBlocksPortfolioReentry.FourAsset
public import CovarianceBlocksPortfolioReentry.Necessity
public import CovarianceBlocksPortfolioReentry.ThreeAsset

/-!
# The classification and the exact counts

The main theorems for a rational matrix `C` whose real form is positive definite, on at least
two assets: the interval property for all positive rational scales and all pairwise distinct
rational returns is equivalent to the block test, a failed test gives re-entry, and under the
test the largest number of persistent sets of held assets is known exactly.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix

/-- An asset that leaves and comes back does not have an interval of holding parameters. -/
theorem ReEnters.not_ordConnected {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ}
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef) {d mu : Fin n → ℚ} (hd : ∀ i, 0 < d i)
    {i : Fin n} (h : ReEnters C d mu i) {w : ℝ → Fin n → ℝ}
    (hw : ∀ t, 0 < t → IsOptimal C d mu t (w t)) :
    ¬ Set.OrdConnected {t : ℝ | 0 < t ∧ 0 < w t i} := by
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, h1, h2, h3, h4, h5, h6, H1, H2, H3⟩ := h
  intro hord
  obtain ⟨w₁, o1, p1⟩ := H1 ((a₁ + b₁) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨w₂, o2, p2⟩ := H2 ((a₂ + b₂) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨w₃, o3, p3⟩ := H3 ((a₃ + b₃) / 2) ⟨by linarith, by linarith⟩
  have q1 : 0 < (a₁ + b₁) / 2 := by linarith
  have q2 : 0 < (a₂ + b₂) / 2 := by linarith
  have q3 : 0 < (a₃ + b₃) / 2 := by linarith
  rw [isOptimal_unique hC hd o1 (hw _ q1)] at p1
  rw [isOptimal_unique hC hd o2 (hw _ q2)] at p2
  rw [isOptimal_unique hC hd o3 (hw _ q3)] at p3
  have := hord.out ⟨q1, p1⟩ ⟨q3, p3⟩
    (⟨by linarith, by linarith⟩ : (a₂ + b₂) / 2 ∈ Set.Icc ((a₁ + b₁) / 2) ((a₃ + b₃) / 2))
  exact this.2.ne' p2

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
  constructor
  · intro h
    by_contra hK
    obtain ⟨d, mu, hd, hmu, i, hi⟩ := exists_reentry hC hK
    obtain ⟨w, hw⟩ := exists_path (by lia) C d mu
    exact hi.not_ordConnected hC hd (fun t _ => hw t) (h d mu hd hmu w (fun t _ => hw t) i)
  · intro hK d mu hd _ w hw i
    refine ⟨fun a ha b hb c hc => ?_⟩
    have hc0 : 0 < c := ha.1.trans_le hc.1
    refine ⟨hc0, ?_⟩
    rcases hc.1.eq_or_lt with rfl | h1
    · exact ha.2
    rcases hc.2.eq_or_lt with rfl | h2
    · exact hb.2
    exact held_between hC hd hK ha.1 h1 h2 (hw a ha.1) (hw c hc0) (hw b hb.1) ha.2 hb.2

/-- For a positive definite rational matrix `C` on at least two assets, if some connected
component has neither type A nor type B, then for some positive rational scales and pairwise
distinct rational returns some asset has positive weight on two open intervals of positive
parameters that are separated by an open interval on which its weight is zero. -/
theorem exists_reentry_of_not_blocks {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : (C.map (fun q : ℚ => (q : ℝ))).PosDef)
    (hK : ¬ ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp) :
    ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧
      ∃ i, ReEnters C d mu i := by
  have _ := hn
  exact exists_reentry hC hK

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
  have hn0 : 0 < n := by lia
  constructor
  · obtain ⟨mu, hmu, h⟩ := exists_returns_count_ge hn0 hC hd
    exact ⟨mu, hmu, le_antisymm h (heldSetCount_le hn0 hC hd hK mu)⟩
  · rintro _ ⟨mu, -, rfl⟩
    exact heldSetCount_le hn0 hC hd hK mu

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
  have hn0 : 0 < n := by lia
  constructor
  · obtain ⟨U, -, hU, hB, hA⟩ := exists_min_subset hC (U := Set.univ)
      (fun K _ => Set.subset_univ _) fun K _ => by
        rw [Set.inter_univ]
        exact (supp_inter_tieSet hC (d := fun _ => 1) (fun _ => one_pos) K).left
    obtain ⟨d, hd, hdU⟩ := exists_scale_of_set hn0 hC hK hB hA
    obtain ⟨mu, hmu, h⟩ := (isGreatest_heldSetCount_fixed_scale hn C hC hK d hd).1
    refine ⟨d, mu, hd, hmu, ?_⟩
    rw [← h, hdU, hU, Nat.sub_sub]
  · rintro _ ⟨d, mu, hd, -, rfl⟩
    obtain ⟨U, hUT, hU, -, -⟩ := exists_min_subset hC (U := tieSet C d)
      (fun K h => typeB_subset_tieSet hC hd h) fun K _ => supp_inter_tieSet hC hd K
    have h1 := Set.ncard_le_ncard hUT (Set.toFinite _)
    have h2 := heldSetCount_le hn0 hC hd hK mu
    lia

end CovarianceBlocksPortfolioReentry
