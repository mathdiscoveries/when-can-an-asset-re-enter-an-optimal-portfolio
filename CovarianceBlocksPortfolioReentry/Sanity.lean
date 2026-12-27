/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Main

/-!
# Witnesses and tests

For each compared theorem with hypotheses, a named theorem shows that all of them can hold
together. For each definition in `Challenge.lean` there is one test that
holds and one that fails.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry.Sanity

open Matrix

/-! ## Witnesses for the hypotheses of the compared theorems -/

/-- The hypotheses of `existsUnique_isOptimal` hold for the identity on two assets. -/
theorem existsUnique_isOptimal_witness :
    ∃ (n : ℕ) (_ : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
      (_ : (C.map (fun q : ℚ => (q : ℝ))).PosDef) (d : Fin n → ℚ) (_ : Fin n → ℚ)
      (_ : ∀ i, 0 < d i) (t : ℝ) (_ : 0 ≤ t), True :=
  ⟨2, le_rfl, 1, one_map_posDef, 1, 0, fun _ => one_pos, 1, zero_le_one, trivial⟩

/-- The hypotheses of `no_reentry_iff_blocks` hold for the identity on two assets. -/
theorem no_reentry_iff_blocks_witness :
    ∃ (n : ℕ) (_ : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
      (_ : (C.map (fun q : ℚ => (q : ℝ))).PosDef), True :=
  ⟨2, le_rfl, 1, one_map_posDef, trivial⟩

/-- The hypotheses of `exists_reentry_of_not_blocks` hold for the three-asset matrix. -/
theorem exists_reentry_of_not_blocks_witness :
    ∃ (n : ℕ) (_ : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
      (_ : (C.map (fun q : ℚ => (q : ℝ))).PosDef)
      (_ : ¬ ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp), True :=
  ⟨3, by norm_num, threeAssetCov, threeAssetCov_posDef, threeAssetCov_not_blocks, trivial⟩

/-- The hypotheses of `isGreatest_heldSetCount` hold for the identity on two assets. -/
theorem isGreatest_heldSetCount_witness :
    ∃ (n : ℕ) (_ : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
      (_ : (C.map (fun q : ℚ => (q : ℝ))).PosDef)
      (_ : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp), True :=
  ⟨2, le_rfl, 1, one_map_posDef, fun _ => Or.inl (typeA_one _), trivial⟩

/-- The hypotheses of `isGreatest_heldSetCount_fixed_scale` hold for the identity on two
assets with unit scales. -/
theorem isGreatest_heldSetCount_fixed_scale_witness :
    ∃ (n : ℕ) (_ : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
      (_ : (C.map (fun q : ℚ => (q : ℝ))).PosDef)
      (_ : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
      (d : Fin n → ℚ) (_ : ∀ i, 0 < d i), True :=
  ⟨2, le_rfl, 1, one_map_posDef, fun _ => Or.inl (typeA_one _), 1, fun _ => one_pos, trivial⟩

/-- Two assets with the identity covariance, unit scales and returns `(1, 0)`: for
`0 ≤ t ≤ 1` the weights are `((1 + t)/2, (1 - t)/2)`. -/
theorem isOptimal_identity_two {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsOptimal (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] t ![(1 + t) / 2, (1 - t) / 2] := by
  refine isOptimal_of_kkt one_map_posDef (fun _ => one_pos) _ t _ ((1 - t) / 2) ⟨?_, ?_⟩ ?_ ?_
  · rw [Fin.forall_fin_two]
    exact ⟨by simp; linarith, by simp; linarith⟩
  · simp [Fin.sum_univ_two]
    ring
  · rw [Fin.forall_fin_two]
    constructor
    · refine le_of_eq ?_
      simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Fin.forall_fin_two]
    constructor
    · simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      right
      ring
    · simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- In the same example only the first asset is held for `t ≥ 1`. -/
theorem isOptimal_identity_two_large {t : ℝ} (h1 : 1 ≤ t) :
    IsOptimal (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] t ![1, 0] := by
  refine isOptimal_of_kkt one_map_posDef (fun _ => one_pos) _ t _ (1 - t) ⟨?_, ?_⟩ ?_ ?_
  · rw [Fin.forall_fin_two]
    exact ⟨by simp, by simp⟩
  · simp [Fin.sum_univ_two]
  · rw [Fin.forall_fin_two]
    exact ⟨by simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      by simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith⟩
  · rw [Fin.forall_fin_two]
    exact ⟨by simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two], by simp⟩

/-- Equal weights are the minimum-variance portfolio of two assets with identity covariance. -/
theorem isOptimal_identity_two_zero :
    IsOptimal (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 0 0 ![1 / 2, 1 / 2] := by
  refine isOptimal_of_kkt one_map_posDef (fun _ => one_pos) _ 0 _ (1 / 2) ⟨?_, ?_⟩ ?_ ?_
  · rw [Fin.forall_fin_two]
    exact ⟨by simp, by simp⟩
  · simp [Fin.sum_univ_two]
    norm_num
  · rw [Fin.forall_fin_two]
    constructor <;> simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Fin.forall_fin_two]
    constructor <;> simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The hypotheses of `mem_tieSet_iff` hold for the identity on two assets. -/
theorem mem_tieSet_iff_witness :
    ∃ (n : ℕ) (_ : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
      (_ : (C.map (fun q : ℚ => (q : ℝ))).PosDef) (d : Fin n → ℚ) (_ : ∀ i, 0 < d i)
      (v : Fin n → ℝ) (_ : IsOptimal C d 0 0 v), True :=
  ⟨2, le_rfl, 1, one_map_posDef, 1, fun _ => one_pos, _, isOptimal_identity_two_zero, trivial⟩

/-- The hypotheses of `exists_tieSet_eq_iff` hold for the identity on two assets. -/
theorem exists_tieSet_eq_iff_witness :
    ∃ (n : ℕ) (_ : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ)
      (_ : (C.map (fun q : ℚ => (q : ℝ))).PosDef)
      (_ : ∀ K : (covGraph C).ConnectedComponent, TypeA C K.supp ∨ TypeB C K.supp)
      (_ : Set (Fin n)), True :=
  ⟨2, le_rfl, 1, one_map_posDef, fun _ => Or.inl (typeA_one _), Set.univ, trivial⟩

/-- The hypothesis of `hiddenBlockCov_reentry` holds for `m = 1`. -/
theorem hiddenBlockCov_reentry_witness : ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1, le_rfl, trivial⟩

/-- The theorem `no_bounded_block_test` has no hypothesis on the bound. -/
theorem no_bounded_block_test_witness : ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

/-! ## Covariance graph and blocks -/

/-- Assets with a nonzero covariance entry are adjacent. -/
theorem covGraph_adj : (covGraph threeAssetCov).Adj 0 1 := by
  simp [covGraph, threeAssetCov]

/-- Assets with a zero covariance entry are not adjacent. -/
theorem covGraph_not_adj : ¬ (covGraph threeAssetCov).Adj 1 2 := by
  simp [covGraph, threeAssetCov]

/-- The entries of a block are those of the matrix. -/
theorem block_entry :
    block threeAssetCov {0, 1} ⟨0, by simp⟩ ⟨1, by simp⟩ = 1 / 2 := by
  simp [block, threeAssetCov]

/-- A block does not replace nonzero entries by zero. -/
theorem block_entry_ne :
    block threeAssetCov {0, 1} ⟨0, by simp⟩ ⟨1, by simp⟩ ≠ 0 := by
  simp [block, threeAssetCov]

/-- Two assets with covariance `1/2` form a type A block, although the entry is not zero. -/
theorem typeA_pair : TypeA !![1, 1 / 2; 1 / 2, 1] (Set.univ : Set (Fin 2)) := by
  refine (typeA_univ_iff_of_mul_eq_one
    (N := !![4 / 3, -(2 / 3); -(2 / 3), 4 / 3]) ?_).2 ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num

/-- A block with a negative covariance does not have type A. -/
theorem not_typeA_threeAsset : ¬ TypeA threeAssetCov Set.univ := by
  intro h
  have := h.1 ⟨0, trivial⟩ ⟨2, trivial⟩
  norm_num [block, threeAssetCov] at this

/-- Nonnegative entries alone do not give type A. The matrix `hiddenBlockCov 1` has positive
entries, and its inverse has a positive entry for the first two assets. -/
theorem not_typeA_hiddenBlock : ¬ TypeA (hiddenBlockCov 1) Set.univ := by
  have e : hiddenBlockCov 1 =
      (!![1, 1 / 8, 1 / 2; 1 / 8, 1, 1 / 2; 1 / 2, 1 / 2, 1] : Matrix (Fin 3) (Fin 3) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hiddenBlockCov, blockThreshold]
  have hN : (!![1, 1 / 8, 1 / 2; 1 / 8, 1, 1 / 2; 1 / 2, 1 / 2, 1] : Matrix (Fin 3) (Fin 3) ℚ) *
      !![48 / 35, 8 / 35, -(4 / 5); 8 / 35, 48 / 35, -(4 / 5); -(4 / 5), -(4 / 5), 9 / 5] =
        1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  intro h
  rw [e] at h
  have := ((typeA_univ_iff_of_mul_eq_one hN).1 h).2 0 1 (by decide)
  norm_num at this

/-- Two assets with covariance `-1/4` form a type B block. -/
theorem typeB_pair : TypeB threeAssetCov {0, 2} := by
  refine ⟨⟨0, by simp, 2, by simp, by decide⟩, ?_⟩
  rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
  · exact absurd rfl hij
  · norm_num [block, threeAssetCov]
  · norm_num [block, threeAssetCov]
  · exact absurd rfl hij

/-- Two assets with covariance `1/2` do not form a type B block. -/
theorem not_typeB_pair : ¬ TypeB threeAssetCov {0, 1} := by
  intro h
  have := h.2 ⟨0, by simp⟩ ⟨1, by simp⟩
    fun e => absurd (congrArg Subtype.val e) (by decide)
  norm_num [block, threeAssetCov] at this

/-- A single asset is not a type B block. -/
theorem not_typeB_singleton : ¬ TypeB threeAssetCov {0} := fun h =>
  Set.not_nontrivial_singleton h.1

/-- The covariance graph of the identity has no edges. -/
theorem covGraph_one (n : ℕ) : covGraph (1 : Matrix (Fin n) (Fin n) ℚ) = ⊥ := by
  ext i j
  simp only [covGraph, SimpleGraph.fromRel_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro hij
  simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]

/-- The identity on two assets has two components of type A. -/
theorem numTypeA_one : numTypeA (1 : Matrix (Fin 2) (Fin 2) ℚ) = 2 := by
  have h : {K : (covGraph (1 : Matrix (Fin 2) (Fin 2) ℚ)).ConnectedComponent |
      TypeA 1 K.supp} =
        Set.range (covGraph (1 : Matrix (Fin 2) (Fin 2) ℚ)).connectedComponentMk := by
    ext K
    refine ⟨fun _ => ?_, fun _ => typeA_one _⟩
    induction K using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact ⟨v, rfl⟩
  rw [numTypeA, h, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro i j hij
  have hr := SimpleGraph.ConnectedComponent.exact hij
  rw [covGraph_one] at hr
  exact SimpleGraph.reachable_bot.1 hr

/-- The three-asset matrix has no component of type A, so the count is not one. -/
theorem numTypeA_threeAsset_ne : numTypeA threeAssetCov ≠ 1 := by
  have h : {K : (covGraph threeAssetCov).ConnectedComponent | TypeA threeAssetCov K.supp} =
      ∅ := by
    ext K
    simp only [Set.mem_ofPred_eq, supp_eq_univ_of_connected threeAssetCov_connected K,
      Set.mem_empty_iff_false, iff_false]
    exact not_typeA_threeAsset
  rw [numTypeA, h, Set.ncard_empty]
  exact zero_ne_one

/-- Two assets with covariance `-1/2` are both counted as type B assets. -/
theorem numTypeBAssets_pair : numTypeBAssets !![1, -1 / 2; -1 / 2, 1] = 2 := by
  have hc : (covGraph !![1, -1 / 2; -1 / 2, 1]).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun v => ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      simp [covGraph]
  have h : {i : Fin 2 | TypeB !![1, -1 / 2; -1 / 2, 1]
      ((covGraph !![1, -1 / 2; -1 / 2, 1]).connectedComponentMk i).supp} = Set.univ := by
    ext i
    simp only [supp_eq_univ_of_connected hc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨⟨0, trivial, 1, trivial, by decide⟩, ?_⟩
    have hM : ∀ i j : Fin 2, i ≠ j →
        (!![1, -1 / 2; -1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℚ) i j ≤ 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    exact fun i j hij => hM i j fun e => hij (Subtype.ext e)
  rw [numTypeBAssets, h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Isolated assets are not counted as type B assets. -/
theorem numTypeBAssets_one_ne : numTypeBAssets (1 : Matrix (Fin 2) (Fin 2) ℚ) ≠ 2 := by
  have h : {i : Fin 2 | TypeB (1 : Matrix (Fin 2) (Fin 2) ℚ)
      ((covGraph (1 : Matrix (Fin 2) (Fin 2) ℚ)).connectedComponentMk i).supp} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨a, ha, b, hb, hab⟩, -⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hb
    have hr := SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
    rw [covGraph_one] at hr
    exact hab (SimpleGraph.reachable_bot.1 hr)
  rw [numTypeBAssets, h, Set.ncard_empty]
  norm_num

/-! ## Portfolios -/

/-- Scaling multiplies the entry `(0, 1)` by both scales. -/
theorem scaledCov_entry : scaledCov threeAssetCov threeAssetScale 0 1 = 5 / 4 := by
  norm_num [scaledCov, threeAssetCov, threeAssetScale]

/-- The diagonal entry is multiplied by the square of the scale, not by the scale. -/
theorem scaledCov_entry_ne : scaledCov threeAssetCov threeAssetScale 0 0 ≠ 5 / 2 := by
  norm_num [scaledCov, threeAssetCov, threeAssetScale]

/-- The objective of the first asset alone at `t = 1` is `1 - 1/2`. -/
theorem objective_value :
    objective (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] 1 ![1, 0] = 1 / 2 := by
  norm_num [objective, scaledCov, Fin.sum_univ_two]

/-- The variance term is not dropped. -/
theorem objective_value_ne :
    objective (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] 1 ![1, 0] ≠ 1 := by
  norm_num [objective, scaledCov, Fin.sum_univ_two]

/-- Equal weights form a portfolio. -/
theorem isPortfolio_half : IsPortfolio ![(1 / 2 : ℝ), 1 / 2] :=
  isOptimal_identity_two_zero.1

/-- A short position is not allowed, even if the weights sum to one. -/
theorem not_isPortfolio_short : ¬ IsPortfolio ![(2 : ℝ), -1] := by
  intro h
  have := h.1 1
  norm_num at this

/-- The weights `(3/4, 1/4)` are optimal at `t = 1/2` for the identity on two assets. -/
theorem isOptimal_half :
    IsOptimal (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] (1 / 2)
      ![(1 + 1 / 2) / 2, (1 - 1 / 2) / 2] :=
  isOptimal_identity_two (by norm_num) (by norm_num)

/-- Holding only the first asset is not optimal at `t = 0`. -/
theorem not_isOptimal_single :
    ¬ IsOptimal (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] 0 ![1, 0] := by
  intro h
  have := h.2 _ isPortfolio_half
  norm_num [objective, scaledCov, Fin.sum_univ_two] at this

/-- Both assets are held for `0 ≤ t < 1`. -/
theorem isHeldSet_both {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    IsHeldSet (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] t {0, 1} := by
  refine ⟨_, isOptimal_identity_two h0 h1.le, ?_⟩
  rw [Fin.forall_fin_two]
  exact ⟨by simp; linarith, by simp; linarith⟩

/-- Only the first asset is held for `t ≥ 1`. -/
theorem isHeldSet_first {t : ℝ} (h1 : 1 ≤ t) :
    IsHeldSet (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] t {0} := by
  refine ⟨_, isOptimal_identity_two_large h1, ?_⟩
  rw [Fin.forall_fin_two]
  exact ⟨by simp, by simp⟩

/-- At `t = 0` the set of held assets is not the first asset alone. -/
theorem not_isHeldSet_first :
    ¬ IsHeldSet (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] 0 {0} := by
  intro h
  have := isHeldSet_unique one_map_posDef (fun _ => one_pos) h (isHeldSet_both le_rfl one_pos)
  exact absurd this (by decide)

/-- The persistent sets of held assets in the identity example. -/
theorem persistentHeldSets_identity :
    persistentHeldSets (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] = {{0, 1}, {0}} := by
  ext S
  simp only [persistentHeldSets, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, ha, hab, h⟩
    have hm := h ((a + b) / 2) ⟨by linarith, by linarith⟩
    rcases lt_or_ge ((a + b) / 2) 1 with h1 | h1
    · exact Or.inl (isHeldSet_unique one_map_posDef (fun _ => one_pos) hm
        (isHeldSet_both (by linarith) h1))
    · exact Or.inr (isHeldSet_unique one_map_posDef (fun _ => one_pos) hm (isHeldSet_first h1))
  · rintro (rfl | rfl)
    · exact ⟨0, 1, le_rfl, one_pos, fun t ht => isHeldSet_both ht.1.le ht.2⟩
    · exact ⟨1, 2, zero_le_one, one_lt_two, fun t ht => isHeldSet_first ht.1.le⟩

/-- The set with both assets persists on an open interval. -/
theorem mem_persistentHeldSets :
    {0, 1} ∈ persistentHeldSets (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] := by
  rw [persistentHeldSets_identity]
  simp

/-- The empty set is never the set of held assets. -/
theorem not_mem_persistentHeldSets :
    ¬ (∅ ∈ persistentHeldSets (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0]) := by
  rw [persistentHeldSets_identity]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The identity on two assets has exactly two persistent sets of held assets, which is
`2 * 2 - 2 - 0`. -/
theorem heldSetCount_identity :
    heldSetCount (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] = 2 := by
  rw [heldSetCount, persistentHeldSets_identity, Set.ncard_pair (by decide)]

/-- The count is not three. -/
theorem heldSetCount_identity_ne :
    heldSetCount (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] ≠ 3 := by
  rw [heldSetCount_identity]
  norm_num

/-- The first asset of the three-asset instance leaves and comes back. -/
theorem reEnters_threeAsset : ReEnters threeAssetCov threeAssetScale threeAssetReturn 0 :=
  threeAsset_reentry.2.2.2.2.2.2.2.2.2

/-- The first asset of the identity example never leaves. -/
theorem not_reEnters_identity :
    ¬ ReEnters (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] 0 := by
  rintro ⟨a₁, b₁, a₂, b₂, a₃, b₃, h1, h2, h3, h4, -, -, -, h, -⟩
  obtain ⟨w, hw, hw0⟩ := h ((a₂ + b₂) / 2) ⟨by linarith, by linarith⟩
  have hpos : ∃ z, IsOptimal (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 ![1, 0] ((a₂ + b₂) / 2) z ∧
      0 < z 0 := by
    rcases lt_or_ge ((a₂ + b₂) / 2) 1 with h5 | h5
    · exact (isHeldSet_both (by linarith) h5).exists_pos (by simp)
    · exact (isHeldSet_first h5).exists_pos (by simp)
  obtain ⟨z, hz, hz0⟩ := hpos
  rw [isOptimal_unique one_map_posDef (fun _ => one_pos) hw hz] at hw0
  exact hz0.ne' hw0

/-- The first asset of the identity example lies in the set `T(C, D)`. -/
theorem mem_tieSet_identity : 0 ∈ tieSet (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 := by
  refine ⟨_, isOptimal_identity_two_zero, ?_⟩
  simp [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- With covariance `1/2` and scales `(1, 3)` the minimum-variance portfolio holds only the
first asset, and the second has strictly larger marginal variance. So it is not in `T`. -/
theorem not_mem_tieSet_pair : ¬ (1 ∈ tieSet !![1, 1 / 2; 1 / 2, 1] ![1, 3]) := by
  have hC : ((!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℚ).map
      (fun q : ℚ => (q : ℝ))).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have h := sum_sq_pos hx
      simp only [Fin.sum_univ_two] at h
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 + x 1)]
  have hd : ∀ i, 0 < (![1, 3] : Fin 2 → ℚ) i := by
    rw [Fin.forall_fin_two]
    norm_num
  have hv : IsOptimal !![1, 1 / 2; 1 / 2, 1] ![1, 3] 0 0 ![1, 0] := by
    refine isOptimal_of_kkt hC hd _ 0 _ 1 ⟨?_, ?_⟩ ?_ ?_
    · rw [Fin.forall_fin_two]
      norm_num
    · simp [Fin.sum_univ_two]
    · rw [Fin.forall_fin_two]
      constructor <;> norm_num [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Fin.forall_fin_two]
      constructor <;> norm_num [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rintro ⟨v, hv', h⟩
  rw [isOptimal_unique hC hd hv' hv] at h
  norm_num [scaledCov, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h

/-! ## The family and the two instances -/

/-- The value `f_1 = 1/4`. -/
theorem blockThreshold_one : blockThreshold 1 = 1 / 4 := by
  norm_num [blockThreshold]

/-- The value `f_1` is not `1/2`. -/
theorem blockThreshold_one_ne : blockThreshold 1 ≠ 1 / 2 := by
  norm_num [blockThreshold]

/-- For `m = 1` the entry of the first two assets is `(0 + 1/4) / 2`. -/
theorem hiddenBlockCov_entry : hiddenBlockCov 1 0 1 = 1 / 8 := by
  norm_num [hiddenBlockCov, blockThreshold]

/-- The entry of the first two assets differs from the common value `1/2`. -/
theorem hiddenBlockCov_entry_ne : hiddenBlockCov 1 0 1 ≠ 1 / 2 := by
  norm_num [hiddenBlockCov, blockThreshold]

/-- An entry of the three-asset matrix. -/
theorem threeAssetCov_entry : threeAssetCov 0 2 = -1 / 4 := by
  simp [threeAssetCov]

/-- The first and third assets are not uncorrelated. -/
theorem threeAssetCov_entry_ne : threeAssetCov 0 2 ≠ 0 := by
  simp [threeAssetCov]

/-- The first scale of the three-asset instance. -/
theorem threeAssetScale_entry : threeAssetScale 0 = 5 / 2 := by
  simp [threeAssetScale]

/-- The scales of the three-asset instance are not all one. -/
theorem threeAssetScale_entry_ne : threeAssetScale 0 ≠ 1 := by
  norm_num [threeAssetScale]

/-- The first return of the three-asset instance. -/
theorem threeAssetReturn_entry : threeAssetReturn 0 = 49 / 40 := by
  simp [threeAssetReturn]

/-- The first two returns of the three-asset instance differ. -/
theorem threeAssetReturn_entry_ne : threeAssetReturn 0 ≠ threeAssetReturn 1 := by
  norm_num [threeAssetReturn]

/-- An entry of the four-asset matrix. -/
theorem fourAssetCov_entry : fourAssetCov 0 1 = 1 / 4 := by
  simp [fourAssetCov]

/-- Entries within a pair and across pairs differ. -/
theorem fourAssetCov_entry_ne : fourAssetCov 0 1 ≠ fourAssetCov 0 2 := by
  norm_num [fourAssetCov]

/-- The first scale of the four-asset instance. -/
theorem fourAssetScale_entry : fourAssetScale 0 = 1000 / 639 := by
  simp [fourAssetScale]

/-- The first two scales of the four-asset instance differ. -/
theorem fourAssetScale_entry_ne : fourAssetScale 0 ≠ fourAssetScale 1 := by
  norm_num [fourAssetScale]

/-- The returns of the four-asset instance are `D` times the stated vector. -/
theorem fourAssetReturn_eq : fourAssetReturn =
    fun i => fourAssetScale i * ![119999 / 100000, 119999 / 100000, 3 / 2, 9 / 4] i := by
  funext i
  fin_cases i <;> norm_num [fourAssetReturn, fourAssetScale]

/-- The second and third returns of the four-asset instance differ. -/
theorem fourAssetReturn_entry_ne : fourAssetReturn 1 ≠ fourAssetReturn 2 := by
  norm_num [fourAssetReturn]

end CovarianceBlocksPortfolioReentry.Sanity
