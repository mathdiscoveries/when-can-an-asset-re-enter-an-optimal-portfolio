/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.BlockTest
public import CovarianceBlocksPortfolioReentry.Necessity

/-!
# A failure that no proper principal block shows

For `m ≥ 1` the matrix `hiddenBlockCov m` is positive definite, all its nonempty proper
principal blocks have type A, and for some positive rational scales and pairwise distinct
rational returns some asset still leaves and comes back. So type A for all principal blocks
of a bounded size does not exclude re-entry.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix

/-- Bounds for the covariance of the first two assets in the matrix of size `q + 3`. -/
theorem hiddenBlock_threshold (q : ℕ) :
    0 < (blockThreshold q + blockThreshold (q + 1)) / 2 ∧
    (blockThreshold q + blockThreshold (q + 1)) / 2 < blockThreshold (q + 1) ∧
    blockThreshold q < (blockThreshold q + blockThreshold (q + 1)) / 2 ∧
    blockThreshold (q + 1) < 1 / 2 := by
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  have h0 : 0 ≤ blockThreshold q := by
    unfold blockThreshold
    positivity
  have h1 : blockThreshold q < blockThreshold (q + 1) := by
    unfold blockThreshold
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : blockThreshold (q + 1) < 1 / 2 := by
    unfold blockThreshold
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨by linarith, by linarith, by linarith, h2⟩

/-- The product of the family matrix with a vector, over any field containing the rational
numbers. -/
theorem hiddenBlock_mulVec {R : Type} [Field R] (φ : ℚ →+* R) (q : ℕ)
    (x : Fin (q + 1 + 2) → R) (k : Fin (q + 1 + 2)) :
    ∑ j, φ (hiddenBlockCov (q + 1) k j) * x j =
      φ (1 / 2) * x k + φ (1 / 2) * ∑ j, x j +
        φ ((blockThreshold q + blockThreshold (q + 1)) / 2 - 1 / 2) *
          (if k = 0 then x 1 else if k = 1 then x 0 else 0) := by
  have h01 : (0 : Fin (q + 1 + 2)) ≠ 1 := by simp
  have hhalf : φ (1 / 2) + φ (1 / 2) = 1 := by
    rw [← map_add]
    norm_num
  have key : ∀ j, φ (hiddenBlockCov (q + 1) k j) * x j =
      φ (1 / 2) * (if j = k then x j else 0) + φ (1 / 2) * x j +
        φ ((blockThreshold q + blockThreshold (q + 1)) / 2 - 1 / 2) *
          (if k = 0 then (if j = 1 then x j else 0)
            else if k = 1 then (if j = 0 then x j else 0) else 0) := by
    intro j
    rw [map_sub, hiddenBlockCov, Matrix.of_apply, Nat.add_sub_cancel]
    by_cases hkj : k = j
    · subst hkj
      have h10 : (1 : Fin (q + 1 + 2)) ≠ 0 := h01.symm
      by_cases hk0 : k = 0
      · subst hk0
        simp only [ite_true, map_one, h01, ite_false]
        linear_combination (-(x 0)) * hhalf
      · by_cases hk1 : k = 1
        · subst hk1
          simp only [ite_true, map_one, h10, ite_false]
          linear_combination (-(x 1)) * hhalf
        · simp only [ite_true, map_one, hk0, hk1, ite_false]
          linear_combination (-(x k)) * hhalf
    · have hjk : j ≠ k := Ne.symm hkj
      by_cases hk0 : k = 0
      · subst hk0
        by_cases hj1 : j = 1
        · subst hj1
          simp only [h01, h01.symm, ite_true, ite_false, true_and, false_and, or_false]
          ring
        · simp [hkj, hjk, hj1, h01]
      · by_cases hk1 : k = 1
        · subst hk1
          by_cases hj0 : j = 0
          · subst hj0
            simp only [h01, h01.symm, ite_true, ite_false, true_and, false_and, false_or]
            ring
          · simp [hkj, hjk, hj0, hk0]
        · simp [hkj, hjk, hk0, hk1]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  · simp
  · by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk1 : k = 1
      · simp [hk1, h01.symm]
      · simp [hk0, hk1]

/-- The family matrix is positive definite. -/
theorem hiddenBlockCov_posDef (q : ℕ) :
    ((hiddenBlockCov (q + 1)).map (fun q : ℚ => (q : ℝ))).PosDef := by
  obtain ⟨p0, -, -, -⟩ := hiddenBlock_threshold q
  have p1 : (blockThreshold q + blockThreshold (q + 1)) / 2 < 1 / 2 := by
    obtain ⟨-, h1, -, h2⟩ := hiddenBlock_threshold q
    linarith
  obtain ⟨p, hp⟩ : ∃ p, p = (blockThreshold q + blockThreshold (q + 1)) / 2 := ⟨_, rfl⟩
  rw [← hp] at p0 p1
  have p0' : (0 : ℝ) < p := by exact_mod_cast p0
  have p1' : (p : ℝ) < 1 / 2 := by
    have : ((p : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast p1
    simpa using this
  have h01 : (0 : Fin (q + 1 + 2)) ≠ 1 := by simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial, hiddenBlockCov,
      Matrix.of_apply]
    congr 1
    by_cases hij : i = j
    · simp [hij]
    · have : (j = 0 ∧ i = 1 ∨ j = 1 ∧ i = 0) ↔ (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) := by tauto
      simp only [hij, Ne.symm hij, ite_false, this]
  · have hsq := sum_sq_pos hx
    have hmv : ∀ k, ((hiddenBlockCov (q + 1)).map (fun q : ℚ => (q : ℝ)) *ᵥ x) k =
        1 / 2 * x k + 1 / 2 * ∑ j, x j +
          (p - 1 / 2) * (if k = 0 then x 1 else if k = 1 then x 0 else 0) := by
      intro k
      have := hiddenBlock_mulVec (Rat.castHom ℝ) q x k
      rw [← hp] at this
      simpa [Matrix.mulVec, dotProduct] using this
    have hform : star x ⬝ᵥ ((hiddenBlockCov (q + 1)).map (fun q : ℚ => (q : ℝ)) *ᵥ x) =
        1 / 2 * ∑ k, x k ^ 2 + 1 / 2 * (∑ k, x k) ^ 2 + (p - 1 / 2) * (2 * (x 0 * x 1)) := by
      simp only [star_trivial, dotProduct, hmv]
      have e1 : ∀ k, x k * (1 / 2 * x k + 1 / 2 * ∑ j, x j +
          (p - 1 / 2) * (if k = 0 then x 1 else if k = 1 then x 0 else 0)) =
          1 / 2 * x k ^ 2 + (1 / 2 * ∑ j, x j) * x k + (p - 1 / 2) *
            ((if k = 0 then x 0 * x 1 else 0) + if k = 1 then x 0 * x 1 else 0) := by
        intro k
        by_cases hk0 : k = 0
        · subst hk0
          simp only [ite_true, h01, ite_false]
          ring
        · by_cases hk1 : k = 1
          · subst hk1
            simp only [ite_true, h01.symm, ite_false]
            ring
          · simp only [hk0, hk1, ite_false]
            ring
      rw [Finset.sum_congr rfl fun k _ => e1 k]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      ring
    have hpair : x 0 ^ 2 + x 1 ^ 2 ≤ ∑ k, x k ^ 2 := by
      rw [← Finset.sum_pair (f := fun k => x k ^ 2) h01]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    rw [hform]
    nlinarith [mul_pos p0' hsq, sq_nonneg (∑ k, x k), sq_nonneg (x 0 - x 1),
      sq_nonneg (x 0 + x 1), mul_nonneg (sub_nonneg.2 p1'.le) (sub_nonneg.2 hpair),
      mul_nonneg (sub_nonneg.2 p1'.le) (sq_nonneg (x 0 - x 1))]

/-- The sign of the solutions on a proper block that contains the first two assets. Here `y`
and `z` are the coordinates of these two assets, `τ` is the sum of all coordinates and `K` is
the number of the other assets. -/
theorem hiddenBlock_signs {p K y z τ : ℚ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hK : 0 ≤ K)
    (hpK : K ≤ 2 * p * (1 + K)) :
    (1 / 2 * y + 1 / 2 * τ + (p - 1 / 2) * z = 1 → 1 / 2 * z + 1 / 2 * τ + (p - 1 / 2) * y = 0 →
      τ = y + z - K * τ → z ≤ 0 ∧ 0 ≤ τ) ∧
    (1 / 2 * y + 1 / 2 * τ + (p - 1 / 2) * z = 0 → 1 / 2 * z + 1 / 2 * τ + (p - 1 / 2) * y = 0 →
      τ = y + z + 2 - K * τ → y ≤ 0 ∧ z ≤ 0 ∧ 0 ≤ τ) := by
  have h1K : 0 < 1 + K := by linarith
  have hD : 0 < 1 + p * (1 + K) := by
    have := mul_pos hp0 h1K
    linarith
  have h1p : 0 < 1 - p := by linarith
  constructor
  · intro e0 e1 e2
    have hs : y + z = (1 + K) * τ := by linarith
    have hτ : τ * (1 + p * (1 + K)) = 1 := by
      have : p * (y + z) + τ = 1 := by linarith
      rw [hs] at this
      linarith
    have hτ0 : 0 < τ := by
      by_contra h
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hD.le]
    refine ⟨?_, hτ0.le⟩
    have hdiff : (1 - p) * (y - z) = 1 := by linarith
    have hz : 2 * (1 - p) * z = (1 - p) * (1 + K) * τ - 1 := by
      have : 2 * (1 - p) * z = (1 - p) * (y + z) - (1 - p) * (y - z) := by ring
      rw [this, hs, hdiff]
      ring
    have hle : (1 - p) * (1 + K) ≤ 1 + p * (1 + K) := by linarith
    have h3 : (1 - p) * (1 + K) * τ ≤ 1 := by
      have h4 := mul_le_mul_of_nonneg_right hle hτ0.le
      linarith
    by_contra h
    have := mul_pos (mul_pos two_pos h1p) (not_le.1 h)
    linarith
  · intro e0 e1 e2
    have hdiff : (1 - p) * (y - z) = 0 := by linarith
    have hyz : y = z := by
      rcases mul_eq_zero.1 hdiff with h | h
      · exact absurd h h1p.ne'
      · linarith
    have hτ : τ = -(2 * p * y) := by
      rw [← hyz] at e0
      linarith
    have hy : y * (1 + p * (1 + K)) = -1 := by
      rw [← hyz, hτ] at e2
      linarith
    have hy0 : y ≤ 0 := by
      by_contra h
      have := mul_pos (not_le.1 h) hD
      linarith
    refine ⟨hy0, hyz ▸ hy0, ?_⟩
    rw [hτ]
    nlinarith [mul_nonneg hp0.le (neg_nonneg.2 hy0)]

/-- Every proper principal block of the family matrix has type A. -/
theorem hiddenBlockCov_typeA (q : ℕ) (S : Set (Fin (q + 1 + 2))) (hS : S ≠ Set.univ) :
    TypeA (hiddenBlockCov (q + 1)) S := by
  classical
  obtain ⟨p0, -, p2, p3⟩ := hiddenBlock_threshold q
  have p1 : (blockThreshold q + blockThreshold (q + 1)) / 2 < 1 / 2 := by
    obtain ⟨-, h1, -, h2⟩ := hiddenBlock_threshold q
    linarith
  have h01 : (0 : Fin (q + 1 + 2)) ≠ 1 := by simp
  refine typeA_of_solve (fun i _ j _ => ?_) fun a ha b hb hab x hx0 hx => ?_
  · rw [hiddenBlockCov, Matrix.of_apply, Nat.add_sub_cancel]
    split_ifs
    · exact zero_le_one
    · exact p0.le
    · norm_num
  obtain ⟨p, hp⟩ : ∃ p, p = (blockThreshold q + blockThreshold (q + 1)) / 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ∑ j, x j := ⟨_, rfl⟩
  have e : ∀ k ∈ S, 1 / 2 * x k + 1 / 2 * τ +
      (p - 1 / 2) * (if k = 0 then x 1 else if k = 1 then x 0 else 0) =
        if k = b then 1 else 0 := by
    intro k hk
    have h1 := hiddenBlock_mulVec (RingHom.id ℚ) q x k
    simp only [RingHom.id_apply] at h1
    rw [hx k hk, ← hp, ← hτ] at h1
    exact h1.symm
  rw [← hp] at p0 p1 p2
  have hxS : ∀ T : Finset (Fin (q + 1 + 2)), (∀ k, k ∈ S → k ∈ T) → ∑ j ∈ T, x j = τ := by
    intro T hT
    rw [hτ]
    exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hx0 k fun h => hk (hT k h)
  by_cases h2 : (0 : Fin (q + 1 + 2)) ∈ S ∧ (1 : Fin (q + 1 + 2)) ∈ S
  · -- the block contains the exceptional pair
    obtain ⟨m0, m1⟩ := h2
    let T : Finset (Fin (q + 1 + 2)) := Finset.univ.filter fun k => k ∈ S ∧ k ≠ 0 ∧ k ≠ 1
    have hT : ∀ k, k ∈ T ↔ k ∈ S ∧ k ≠ 0 ∧ k ≠ 1 := fun k => by simp [T]
    have t0 : (0 : Fin (q + 1 + 2)) ∉ insert (1 : Fin (q + 1 + 2)) T := by
      simp [hT, h01]
    have t1 : (1 : Fin (q + 1 + 2)) ∉ T := by simp [hT]
    have hsum : x 0 + (x 1 + ∑ j ∈ T, x j) = τ := by
      rw [← hxS (insert 0 (insert 1 T)) fun k hk => ?_, Finset.sum_insert t0,
        Finset.sum_insert t1]
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hk1 : k = 1
        · simp [hk1]
        · simp [hT, hk, hk0, hk1]
    have hcard : T.card ≤ q := by
      have h3 : insert 0 (insert 1 T) ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro h
        refine hS (Set.eq_univ_of_forall fun k => ?_)
        have hk : k ∈ insert 0 (insert 1 T) := h ▸ Finset.mem_univ k
        simp only [Finset.mem_insert, hT] at hk
        rcases hk with rfl | rfl | hk
        · exact m0
        · exact m1
        · exact hk.1
      have h4 := Finset.card_lt_card h3
      rw [Finset.card_insert_of_notMem t0, Finset.card_insert_of_notMem t1, Finset.card_univ,
        Fintype.card_fin] at h4
      lia
    have hK : (0 : ℚ) ≤ T.card := Nat.cast_nonneg _
    have hpK : (T.card : ℚ) ≤ 2 * p * (1 + T.card) := by
      have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg q
      have h5 : (T.card : ℚ) ≤ q := by exact_mod_cast hcard
      have h6 : (q : ℚ) < 2 * p * (q + 1) := by
        have h7 : (q : ℚ) / (2 * (q + 1)) < p := p2
        rw [div_lt_iff₀ (by positivity)] at h7
        linarith
      -- the threshold increases with the size of the block
      have h8 : (1 - 2 * p) * T.card ≤ (1 - 2 * p) * q :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
      linarith
    have hord : ∀ k ∈ T, x k = (if k = b then 2 else 0) - τ := by
      intro k hk
      obtain ⟨k1, k2, k3⟩ := (hT k).1 hk
      have := e k k1
      simp only [k2, k3, ite_false, mul_zero, add_zero] at this
      split_ifs at this ⊢ <;> linarith
    have hsumT : ∑ j ∈ T, x j = (if b ∈ T then 2 else 0) - T.card * τ := by
      rw [Finset.sum_congr rfl hord, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.sum_const, nsmul_eq_mul]
    have e0 := e 0 m0
    have e1 := e 1 m1
    simp only [ite_true, h01.symm, ite_false] at e0 e1
    have haT : ∀ k ∈ T, k ≠ b → 0 ≤ τ → x k ≤ 0 := by
      intro k hk hkb h
      rw [hord k hk]
      simp only [hkb, ite_false]
      linarith
    by_cases hb0 : b = 0
    · have hbT : b ∉ T := by simp [hT, hb0]
      simp only [hbT, ite_false] at hsumT
      simp only [hb0, ite_true, h01.symm, ite_false] at e0 e1
      obtain ⟨g1, g2⟩ := (hiddenBlock_signs p0 p1 hK hpK).1 e0 e1 (by linarith)
      by_cases ha1 : a = 1
      · rw [ha1]; exact g1
      · exact haT a ((hT a).2 ⟨ha, fun h => hab (h.trans hb0.symm), ha1⟩) hab g2
    · by_cases hb1 : b = 1
      · have hbT : b ∉ T := by simp [hT, hb1]
        simp only [hbT, ite_false] at hsumT
        simp only [hb1, h01, ite_true, ite_false] at e0 e1
        obtain ⟨g1, g2⟩ := (hiddenBlock_signs p0 p1 hK hpK).1 e1 e0 (by linarith)
        by_cases ha0 : a = 0
        · rw [ha0]; exact g1
        · exact haT a ((hT a).2 ⟨ha, ha0, fun h => hab (h.trans hb1.symm)⟩) hab g2
      · have hbT : b ∈ T := (hT b).2 ⟨hb, hb0, hb1⟩
        simp only [hbT, ite_true] at hsumT
        simp only [Ne.symm hb0, Ne.symm hb1, ite_false] at e0 e1
        obtain ⟨g1, g2, g3⟩ := (hiddenBlock_signs p0 p1 hK hpK).2 e0 e1 (by linarith)
        by_cases ha0 : a = 0
        · rw [ha0]; exact g1
        · by_cases ha1 : a = 1
          · rw [ha1]; exact g2
          · exact haT a ((hT a).2 ⟨ha, ha0, ha1⟩) hab g3
  · -- the block misses one of the first two assets, so all its covariances are `1/2`
    have hord : ∀ k ∈ S, x k = (if k = b then 2 else 0) - τ := by
      intro k hk
      have h3 : (if k = 0 then x 1 else if k = 1 then x 0 else 0) = 0 := by
        by_cases hk0 : k = 0
        · have : (1 : Fin (q + 1 + 2)) ∉ S := fun h => h2 ⟨hk0 ▸ hk, h⟩
          simp [hk0, hx0 1 this]
        · by_cases hk1 : k = 1
          · have : (0 : Fin (q + 1 + 2)) ∉ S := fun h => h2 ⟨h, hk1 ▸ hk⟩
            simp [hk1, hx0 0 this]
          · simp [hk0, hk1]
      have := e k hk
      rw [h3, mul_zero, add_zero] at this
      split_ifs at this ⊢ <;> linarith
    let T : Finset (Fin (q + 1 + 2)) := Finset.univ.filter fun k => k ∈ S
    have hT : ∀ k, k ∈ T ↔ k ∈ S := fun k => by simp [T]
    have hsumT : τ = 2 - T.card * τ := by
      have h4 := hxS T fun k hk => (hT k).2 hk
      rw [Finset.sum_congr rfl fun k hk => hord k ((hT k).1 hk), Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul] at h4
      simp only [(hT b).2 hb, ite_true] at h4
      exact h4.symm
    have hτ0 : 0 ≤ τ := by
      by_contra h
      have hK : (0 : ℚ) ≤ T.card := Nat.cast_nonneg _
      nlinarith [mul_nonneg hK (neg_nonneg.2 (not_le.1 h).le)]
    rw [hord a ha]
    simp only [hab, ite_false]
    linarith

/-- For every `m ≥ 1` the matrix `hiddenBlockCov m`, of size `m + 2`, is positive definite and
every nonempty proper principal block of it has type A. Still, for some positive rational
scales and pairwise distinct rational returns, some asset leaves and comes back. -/
theorem hiddenBlockCov_reentry (m : ℕ) (hm : 1 ≤ m) :
    ((hiddenBlockCov m).map (fun q : ℚ => (q : ℝ))).PosDef ∧
    (∀ S : Set (Fin (m + 2)), S.Nonempty → S ≠ Set.univ → TypeA (hiddenBlockCov m) S) ∧
    ∃ d mu : Fin (m + 2) → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧
      ∃ i, ReEnters (hiddenBlockCov m) d mu i := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by lia⟩
  refine ⟨hiddenBlockCov_posDef q, fun S _ hS => hiddenBlockCov_typeA q S hS, ?_⟩
  obtain ⟨-, p1, -, -⟩ := hiddenBlock_threshold q
  obtain ⟨p, hp⟩ : ∃ p, p = (blockThreshold q + blockThreshold (q + 1)) / 2 := ⟨_, rfl⟩
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hq2 : (0 : ℝ) < q + 2 := by linarith
  have hp1 : (p : ℝ) + 1 / 2 * (1 / (q + 2)) < 1 / 2 := by
    rw [← hp] at p1
    have h1 : (p : ℝ) < ((blockThreshold (q + 1) : ℚ) : ℝ) := by exact_mod_cast p1
    have h2 : ((blockThreshold (q + 1) : ℚ) : ℝ) = 1 / 2 - 1 / 2 * (1 / (q + 2)) := by
      unfold blockThreshold
      push_cast
      field_simp
      ring
    linarith
  have h01 : (0 : Fin (q + 1 + 2)) ≠ 1 := by simp
  -- the two unit vectors minus their regressions on the other assets
  let c : ℝ := 1 / (q + 2)
  have hc : 0 < c := one_div_pos.2 hq2
  let F : Fin (q + 1 + 2) → ℝ := fun k => if k = 0 then 1 else if k = 1 then 0 else -c
  let F' : Fin (q + 1 + 2) → ℝ := fun k => if k = 1 then 1 else if k = 0 then 0 else -c
  have hss0 : ∀ k : Fin (q + 1), k.succ.succ ≠ (0 : Fin (q + 1 + 2)) := fun k =>
    Fin.succ_ne_zero _
  have hss1 : ∀ k : Fin (q + 1), k.succ.succ ≠ (1 : Fin (q + 1 + 2)) := fun k h => by
    have := congrArg Fin.val h
    simp at this
  have hcs : (1 : ℝ) + (q + 1) * -c = c := by
    simp only [c]
    field_simp
    ring
  have s1 : (Fin.succ (0 : Fin (q + 1 + 1))) = (1 : Fin (q + 1 + 2)) := rfl
  have hsF : ∑ k, F k = c := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, s1]
    simp only [F, hss0, hss1, h01.symm, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  have hsF' : ∑ k, F' k = c := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, s1]
    simp only [F', hss0, hss1, h01, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  have hmv : ∀ (x : Fin (q + 1 + 2) → ℝ) (k),
      ((hiddenBlockCov (q + 1)).map (fun q : ℚ => (q : ℝ)) *ᵥ x) k =
        1 / 2 * x k + 1 / 2 * ∑ j, x j +
          (p - 1 / 2) * (if k = 0 then x 1 else if k = 1 then x 0 else 0) := by
    intro x k
    have := hiddenBlock_mulVec (Rat.castHom ℝ) q x k
    rw [← hp] at this
    simpa [Matrix.mulVec, dotProduct] using this
  let S : Finset (Fin (q + 1 + 2)) := Finset.univ.filter fun k => k ≠ 0 ∧ k ≠ 1
  have hS : ∀ k, k ∈ S ↔ k ≠ 0 ∧ k ≠ 1 := fun k => by simp [S]
  suffices h : ∃ d mu : Fin (q + 1 + 2) → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧
      ReEnters (hiddenBlockCov (q + 1)) d mu 0 by
    obtain ⟨d, mu, h1, h2, h3⟩ := h
    exact ⟨d, mu, h1, h2, 0, h3⟩
  refine exists_reentry_of_elimination (hiddenBlockCov_posDef q)
    (S := S) (i := 0) (j := 1) (F := F) (F' := F') h01 (by simp [hS]) (by simp [hS])
    (by simp [F]) (fun k hk hk0 => ?_) (fun k hk => ?_) (by simp [F']) (fun k hk hk1 => ?_)
    (fun k hk => ?_) ?_ ⟨(0 : Fin (q + 1)).succ.succ, (hS _).2 ⟨hss0 0, hss1 0⟩, ?_⟩
  · have hk1 : k = 1 := by
      by_contra h
      exact hk ((hS k).2 ⟨hk0, h⟩)
    simp [F, hk1, h01.symm]
  · obtain ⟨k0, k1⟩ := (hS k).1 hk
    rw [hmv, hsF]
    simp only [F, k0, k1, ite_false]
    ring
  · have hk0 : k = 0 := by
      by_contra h
      exact hk ((hS k).2 ⟨h, hk1⟩)
    simp [F', hk0, h01]
  · obtain ⟨k0, k1⟩ := (hS k).1 hk
    rw [hmv, hsF']
    simp only [F', k0, k1, ite_false]
    ring
  · rw [hmv, hsF]
    simp only [F, h01.symm, ite_true, ite_false]
    have : 1 / 2 * c = 1 / 2 * (1 / ((q : ℝ) + 2)) := rfl
    linarith
  · simp only [F, hss0, hss1, ite_false]
    linarith

/-- Type A for all principal blocks of a bounded size does not exclude re-entry. For every
bound `k` there is a positive definite rational matrix on at least two assets such that every
nonempty principal block on at most `k` assets has type A, and yet some asset leaves and comes
back for some positive rational scales and pairwise distinct rational returns. -/
theorem no_bounded_block_test (k : ℕ) :
    ∃ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℚ), 2 ≤ n ∧
      (C.map (fun q : ℚ => (q : ℝ))).PosDef ∧
      (∀ S : Set (Fin n), S.Nonempty → S.ncard ≤ k → TypeA C S) ∧
      ∃ d mu : Fin n → ℚ, (∀ i, 0 < d i) ∧ Function.Injective mu ∧
        ∃ i, ReEnters C d mu i := by
  obtain ⟨h1, h2, h3⟩ := hiddenBlockCov_reentry (k + 1) (by lia)
  refine ⟨k + 1 + 2, hiddenBlockCov (k + 1), by lia, h1, fun S hS hcard => h2 S hS ?_, h3⟩
  rintro rfl
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  lia

end CovarianceBlocksPortfolioReentry
