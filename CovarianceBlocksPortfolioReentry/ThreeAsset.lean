/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Basic
public import Mathlib.Tactic.FinCases

/-!
# The three-asset instance

The optimal portfolio is written down on each of the five open intervals and checked with the
first-order conditions.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix

/-- The three-asset covariance matrix is positive definite. -/
theorem threeAssetCov_posDef : (threeAssetCov.map (fun q : ℚ => (q : ℝ))).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [threeAssetCov]
  · have h := sum_sq_pos hx
    simp only [Fin.sum_univ_three] at h
    simp [threeAssetCov, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- The covariance graph of the three-asset instance is connected. -/
theorem threeAssetCov_connected : (covGraph threeAssetCov).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun v => ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    simp [covGraph, threeAssetCov]
  · refine SimpleGraph.Adj.reachable ?_
    simp [covGraph, threeAssetCov]

/-- The single component of the three-asset instance has neither type. -/
theorem threeAssetCov_not_blocks :
    ¬ ∀ K : (covGraph threeAssetCov).ConnectedComponent,
      TypeA threeAssetCov K.supp ∨ TypeB threeAssetCov K.supp := by
  intro h
  have h0 := h ((covGraph threeAssetCov).connectedComponentMk 0)
  rw [supp_eq_univ_of_connected threeAssetCov_connected] at h0
  rcases h0 with h0 | h0
  · have := h0.1 ⟨0, trivial⟩ ⟨2, trivial⟩
    norm_num [block, threeAssetCov] at this
  · have := h0.2 ⟨0, trivial⟩ ⟨1, trivial⟩
      fun e => absurd (congrArg Subtype.val e) (by decide)
    norm_num [block, threeAssetCov] at this

/-- The scales of the three-asset instance are positive. -/
theorem threeAssetScale_pos : ∀ i, 0 < threeAssetScale i := by
  intro i
  fin_cases i <;> norm_num [threeAssetScale]

/-- The returns of the three-asset instance are pairwise distinct. -/
theorem threeAssetReturn_injective : Function.Injective threeAssetReturn := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [threeAssetReturn]

/-- The first-order conditions of the three-asset instance in coordinates. -/
theorem threeAsset_isOptimal {a b c t u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1)
    (g0 : 0 ≤ 25 / 4 * a + 5 / 4 * b - 5 / 8 * c - t * (49 / 40) - u)
    (g1 : 0 ≤ 5 / 4 * a + b - t - u) (g2 : 0 ≤ -(5 / 8) * a + c - u)
    (s0 : a * (25 / 4 * a + 5 / 4 * b - 5 / 8 * c - t * (49 / 40) - u) = 0)
    (s1 : b * (5 / 4 * a + b - t - u) = 0) (s2 : c * (-(5 / 8) * a + c - u) = 0) :
    IsOptimal threeAssetCov threeAssetScale threeAssetReturn t ![a, b, c] := by
  have e0 : ((scaledCov threeAssetCov threeAssetScale) *ᵥ ![a, b, c]) 0 =
      25 / 4 * a + 5 / 4 * b - 5 / 8 * c := by
    simp [scaledCov, threeAssetCov, threeAssetScale, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  have e1 : ((scaledCov threeAssetCov threeAssetScale) *ᵥ ![a, b, c]) 1 = 5 / 4 * a + b := by
    norm_num [scaledCov, threeAssetCov, threeAssetScale, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have e2 : ((scaledCov threeAssetCov threeAssetScale) *ᵥ ![a, b, c]) 2 =
      -(5 / 8) * a + c := by
    simp [scaledCov, threeAssetCov, threeAssetScale, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  have m0 : ((threeAssetReturn 0 : ℚ) : ℝ) = 49 / 40 := by norm_num [threeAssetReturn]
  have m1 : ((threeAssetReturn 1 : ℚ) : ℝ) = 1 := by norm_num [threeAssetReturn]
  have m2 : ((threeAssetReturn 2 : ℚ) : ℝ) = 0 := by norm_num [threeAssetReturn]
  refine isOptimal_of_kkt threeAssetCov_posDef threeAssetScale_pos _ t _ u ⟨?_, ?_⟩ ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨ha, hb, hc⟩
  · simpa [Fin.sum_univ_three] using hs
  · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_, ?_⟩
    · rw [e0, m0]; exact g0
    · change 0 ≤ ((scaledCov threeAssetCov threeAssetScale) *ᵥ ![a, b, c]) 1 - _ - _
      rw [e1]
      change 0 ≤ _ - t * ((threeAssetReturn 1 : ℚ) : ℝ) - u
      rw [m1, mul_one]; exact g1
    · change 0 ≤ ((scaledCov threeAssetCov threeAssetScale) *ᵥ ![a, b, c]) 2 - _ - _
      rw [e2]
      change 0 ≤ _ - t * ((threeAssetReturn 2 : ℚ) : ℝ) - u
      rw [m2, mul_zero, sub_zero]; exact g2
  · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_, ?_⟩
    · rw [e0, m0]; exact s0
    · change b * (((scaledCov threeAssetCov threeAssetScale) *ᵥ ![a, b, c]) 1 - _ - _) = 0
      rw [e1]
      change b * (_ - t * ((threeAssetReturn 1 : ℚ) : ℝ) - u) = 0
      rw [m1, mul_one]; exact s1
    · change c * (((scaledCov threeAssetCov threeAssetScale) *ᵥ ![a, b, c]) 2 - _ - _) = 0
      rw [e2]
      change c * (_ - t * ((threeAssetReturn 2 : ℚ) : ℝ) - u) = 0
      rw [m2, mul_zero, sub_zero]; exact s2

/-- On `(0, 15/17)` all three assets are held. -/
theorem threeAsset_held₁ {t : ℝ} (h0 : 0 < t) (h1 : t < 15 / 17) :
    IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {0, 1, 2} := by
  have a0 : 0 < 24 / 559 - 136 / 2795 * t := by linarith
  have b0 : 0 < 245 / 559 + 1593 / 2795 * t := by linarith
  have c0 : 0 < 290 / 559 - 1457 / 2795 * t := by linarith
  refine ⟨_, threeAsset_isOptimal (u := 275 / 559 - 1372 / 2795 * t) a0.le b0.le c0.le
    (by ring) (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))
    (by ring) (by ring) (by ring), fun i => ?_⟩
  fin_cases i
  · simpa using a0
  · simpa using b0
  · simpa using c0

/-- On `(15/17, 1)` the second and third assets are held. -/
theorem threeAsset_held₂ {t : ℝ} (h0 : 15 / 17 < t) (h1 : t < 1) :
    IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {1, 2} := by
  have b0 : 0 < 1 / 2 + 1 / 2 * t := by linarith
  have c0 : 0 < 1 / 2 - 1 / 2 * t := by linarith
  refine ⟨_, threeAsset_isOptimal (u := 1 / 2 - 1 / 2 * t) le_rfl b0.le c0.le
    (by ring) (by linarith) (le_of_eq (by ring)) (le_of_eq (by ring))
    (by ring) (by ring) (by ring), fun i => ?_⟩
  fin_cases i
  · simp
  · simpa using b0
  · simpa using c0

/-- On `(1, 10/9)` only the second asset is held. -/
theorem threeAsset_held₃ {t : ℝ} (h0 : 1 < t) (h1 : t < 10 / 9) :
    IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {1} := by
  refine ⟨_, threeAsset_isOptimal (u := 1 - t) (le_refl 0) zero_le_one (le_refl 0)
    (by ring) (by linarith) (le_of_eq (by ring)) (by linarith)
    (by ring) (by ring) (by ring), fun i => ?_⟩
  fin_cases i <;> simp

/-- On `(10/9, 200/9)` the first and second assets are held. -/
theorem threeAsset_held₄ {t : ℝ} (h0 : 10 / 9 < t) (h1 : t < 200 / 9) :
    IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {0, 1} := by
  have a0 : 0 < -(1 / 19) + 9 / 190 * t := by linarith
  have b0 : 0 < 20 / 19 - 9 / 190 * t := by linarith
  refine ⟨_, threeAsset_isOptimal (u := 75 / 76 - 751 / 760 * t) a0.le b0.le (le_refl 0)
    (by ring) (le_of_eq (by ring)) (le_of_eq (by ring)) (by linarith)
    (by ring) (by ring) (by ring), fun i => ?_⟩
  fin_cases i
  · simpa using a0
  · simpa using b0
  · simp

/-- Beyond `200/9` only the first asset is held. -/
theorem threeAsset_held₅ {t : ℝ} (h0 : 200 / 9 < t) :
    IsHeldSet threeAssetCov threeAssetScale threeAssetReturn t {0} := by
  refine ⟨_, threeAsset_isOptimal (u := 25 / 4 - 49 / 40 * t) zero_le_one (le_refl 0)
    (le_refl 0) (by ring) (le_of_eq (by ring)) (by linarith) (by linarith)
    (by ring) (by ring) (by ring), fun i => ?_⟩
  fin_cases i <;> simp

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

  refine ⟨threeAssetCov_posDef, threeAssetScale_pos, threeAssetReturn_injective,
    threeAssetCov_not_blocks, fun t ht => threeAsset_held₁ ht.1 ht.2,
    fun t ht => threeAsset_held₂ ht.1 ht.2, fun t ht => threeAsset_held₃ ht.1 ht.2,
    fun t ht => threeAsset_held₄ ht.1 ht.2, fun t ht => threeAsset_held₅ ht, ?_⟩
  refine ⟨1 / 2, 15 / 17, 1, 10 / 9, 10 / 9, 200 / 9, by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, by norm_num, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (threeAsset_held₁ (by linarith [ht.1]) ht.2).exists_pos (by simp)
  · exact (threeAsset_held₃ ht.1 ht.2).exists_eq_zero (by simp)
  · exact (threeAsset_held₄ ht.1 ht.2).exists_pos (by simp)

end CovarianceBlocksPortfolioReentry
