/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.BlockTest
public import CovarianceBlocksPortfolioReentry.Path
public import Mathlib.Tactic.FinCases

/-!
# The four-asset instance

Every principal block on three assets has type A and the full block has neither type. The sets
of held assets are computed near three parameters with exact rational solutions of the
first-order conditions.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix

/-- The four-asset covariance matrix is positive definite. -/
theorem fourAssetCov_posDef : (fourAssetCov.map (fun q : ℚ => (q : ℝ))).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [fourAssetCov]
  · have h := sum_sq_pos hx
    simp only [Fin.sum_univ_four] at h
    simp [fourAssetCov, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2 + x 3), sq_nonneg (x 0 + x 1), sq_nonneg (x 2 + x 3),
      sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 3)]

/-- The covariance graph of the four-asset instance is connected. -/
theorem fourAssetCov_connected : (covGraph fourAssetCov).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun v => ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  all_goals
    refine SimpleGraph.Adj.reachable ?_
    simp [covGraph, fourAssetCov]

/-- The scales of the four-asset instance are positive. -/
theorem fourAssetScale_pos : ∀ i, 0 < fourAssetScale i := by
  intro i
  fin_cases i <;> norm_num [fourAssetScale]

/-- The returns of the four-asset instance are pairwise distinct. -/
theorem fourAssetReturn_injective : Function.Injective fourAssetReturn := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [fourAssetReturn]

/-- Every principal block on three assets has type A. -/
theorem fourAssetCov_typeA_three (S : Set (Fin 4)) (hS : S.ncard = 3) :
    TypeA fourAssetCov S := by
  obtain ⟨l, hl⟩ : ∃ l, Sᶜ = {l} := by
    rw [← Set.ncard_eq_one]
    have := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    lia
  have hmem : ∀ k, k ∈ S ↔ k ≠ l := fun k => by
    rw [← Set.notMem_compl_iff, hl, Set.mem_singleton_iff]
  refine typeA_of_solve (fun i _ j _ => ?_) fun a ha b hb hab x hx0 hx => ?_
  · fin_cases i <;> fin_cases j <;> norm_num [fourAssetCov]
  rw [hmem] at ha hb
  have h0 : x l = 0 := hx0 l (by simp [hmem])
  have e : ∀ k, k ≠ l → fourAssetCov k 0 * x 0 + fourAssetCov k 1 * x 1 +
      fourAssetCov k 2 * x 2 + fourAssetCov k 3 * x 3 = if k = b then 1 else 0 := by
    intro k hk
    rw [← hx k ((hmem k).2 hk), Fin.sum_univ_four]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  clear e hx hx0 hmem hl
  fin_cases l <;> fin_cases b <;> first
    | exact absurd rfl hb
    | (simp [fourAssetCov] at h0 e0 e1 e2 e3
       fin_cases a <;> first
        | exact absurd rfl ha
        | exact absurd rfl hab
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith))

/-- The full four-asset block does not have type A. -/
theorem fourAssetCov_not_typeA : ¬ TypeA fourAssetCov Set.univ := by
  have hN : fourAssetCov * !![496 / 369, 4 / 369, -(160 / 369), -(160 / 369);
      4 / 369, 496 / 369, -(160 / 369), -(160 / 369);
      -(160 / 369), -(160 / 369), 496 / 369, 4 / 369;
      -(160 / 369), -(160 / 369), 4 / 369, 496 / 369] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [fourAssetCov, Matrix.mul_apply, Fin.sum_univ_four]
  intro h
  have := ((typeA_univ_iff_of_mul_eq_one hN).1 h).2 0 1 (by decide)
  norm_num at this

/-- The full four-asset block does not have type B. -/
theorem fourAssetCov_not_typeB : ¬ TypeB fourAssetCov Set.univ := by
  intro h
  have := h.2 ⟨0, trivial⟩ ⟨1, trivial⟩ fun e => absurd (congrArg Subtype.val e) (by decide)
  norm_num [block, fourAssetCov] at this

/-- The strict solution at `u = 1/10`, with all four assets. -/
theorem fourAsset_sol₁ : IsStrictSol (fourAssetCov.map (fun q : ℚ => (q : ℝ)))
    (fun i => ((fourAssetReturn i : ℝ) + 1 / 10) / fourAssetScale i) {0, 1, 2, 3}
    ![2447 / 1845000, 337253 / 1845000, 235487 / 230625, 466112 / 230625] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro k
    fin_cases k <;> norm_num [fourAssetCov, fourAssetReturn, fourAssetScale, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]

/-- The strict solution at `u = 0`, with the third and fourth assets. -/
theorem fourAsset_sol₂ : IsStrictSol (fourAssetCov.map (fun q : ℚ => (q : ℝ)))
    (fun i => ((fourAssetReturn i : ℝ) + 0) / fourAssetScale i) {2, 3} ![0, 0, 1, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro k
    fin_cases k <;> norm_num [fourAssetCov, fourAssetReturn, fourAssetScale, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]

/-- The strict solution at `u = -1/10`, with all assets except the second. -/
theorem fourAsset_sol₃ : IsStrictSol (fourAssetCov.map (fun q : ℚ => (q : ℝ)))
    (fun i => ((fourAssetReturn i : ℝ) + -(1 / 10)) / fourAssetScale i) {0, 2, 3}
    ![3 / 24800, 0, 71297 / 77500, 148797 / 77500] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro k
    fin_cases k <;> norm_num [fourAssetCov, fourAssetReturn, fourAssetScale, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]

/-- **Four-asset instance.** The matrix is positive definite, the scales are positive and the
returns are pairwise distinct. Every principal block on three assets has type A, the assets
form a single component, and the full block has neither type. The sets of held assets are
`{1,2,3,4}`, `{3,4}` and `{1,3,4}`, in the numbering of the text, throughout neighborhoods of
the three increasing parameters `615000000/2096287211`, `1/3` and `24800000/70431997`. So the
first asset leaves and comes back. -/
theorem fourAsset_reentry :
    (fourAssetCov.map (fun q : ℚ => (q : ℝ))).PosDef ∧
    (∀ i, 0 < fourAssetScale i) ∧ Function.Injective fourAssetReturn ∧
    (∀ S : Set (Fin 4), S.ncard = 3 → TypeA fourAssetCov S) ∧
    (covGraph fourAssetCov).Connected ∧
    ¬ TypeA fourAssetCov Set.univ ∧ ¬ TypeB fourAssetCov Set.univ ∧
    (615000000 / 2096287211 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 24800000 / 70431997 ∧
    (∀ᶠ t in nhds (615000000 / 2096287211 : ℝ),
      IsHeldSet fourAssetCov fourAssetScale fourAssetReturn t {0, 1, 2, 3}) ∧
    (∀ᶠ t in nhds (1 / 3 : ℝ),
      IsHeldSet fourAssetCov fourAssetScale fourAssetReturn t {2, 3}) ∧
    (∀ᶠ t in nhds (24800000 / 70431997 : ℝ),
      IsHeldSet fourAssetCov fourAssetScale fourAssetReturn t {0, 2, 3}) ∧
    ReEnters fourAssetCov fourAssetScale fourAssetReturn 0 := by
  have h1 := fourAsset_sol₁.eventually_isHeldSet fourAssetCov_posDef fourAssetScale_pos
    (m := 2096287211 / 615000000) (by norm_num [fourAssetScale, Fin.sum_univ_four])
    (by norm_num)
  have h2 := fourAsset_sol₂.eventually_isHeldSet fourAssetCov_posDef fourAssetScale_pos
    (m := 3) (by norm_num [fourAssetScale, Fin.sum_univ_four]) (by norm_num)
  have h3 := fourAsset_sol₃.eventually_isHeldSet fourAssetCov_posDef fourAssetScale_pos
    (m := 70431997 / 24800000) (by norm_num [fourAssetScale, Fin.sum_univ_four]) (by norm_num)
  rw [one_div_div] at h1 h3
  have l1 : (615000000 / 2096287211 : ℝ) < 1 / 3 := by norm_num
  have l2 : (1 / 3 : ℝ) < 24800000 / 70431997 := by norm_num
  exact ⟨fourAssetCov_posDef, fourAssetScale_pos, fourAssetReturn_injective,
    fourAssetCov_typeA_three, fourAssetCov_connected, fourAssetCov_not_typeA,
    fourAssetCov_not_typeB, l1, l2, h1, h2, h3,
    reEnters_of_eventually (by norm_num) l1 l2 h1 h2 h3 (by simp) (by simp) (by simp)⟩

end CovarianceBlocksPortfolioReentry
