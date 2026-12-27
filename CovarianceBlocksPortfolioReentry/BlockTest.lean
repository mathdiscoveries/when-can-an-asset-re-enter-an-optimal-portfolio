/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Basic

/-!
# A test for type A by solving equations

A nonnegative block has type A when every vector supported on it that solves the equations for
a unit vector is nonpositive at the other coordinates.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ}

/-- The entries of the inverse of a block, from the solutions of its equations. -/
theorem block_inv_nonpos {S : Set (Fin n)} (i₁ : Fintype S) (i₂ : DecidableEq S)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x : Fin n → ℚ, (∀ k, k ∉ S → x k = 0) →
      (∀ k ∈ S, ∑ j, C k j * x j = if k = b then 1 else 0) → x a ≤ 0)
    (a b : S) (hab : a ≠ b) : (block C S)⁻¹ a b ≤ 0 := by
  classical
  by_cases hdet : IsUnit (block C S).det
  · have hm := Matrix.mul_nonsing_inv _ hdet
    set B := (block C S)⁻¹ with hB
    let x : Fin n → ℚ := fun k => if hk : k ∈ S then B ⟨k, hk⟩ b else 0
    have hx : ∀ k : S, x k = B k b := fun k => by simp [x]
    have hx0 : ∀ k, k ∉ S → x k = 0 := fun k hk => by simp [x, hk]
    rw [← hx a]
    refine h a a.2 b b.2 (fun e => hab (Subtype.ext e)) x hx0 fun k hk => ?_
    have h1 : ∑ j, C k j * x j = ∑ j : S, C k j * x j := by
      have h2 : ∑ j ∈ Finset.univ.filter (· ∈ S), C k j * x j = ∑ j : S, C k j * x j :=
        Finset.sum_subtype _ (by simp) _
      rw [← h2]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      rw [hx0 j (by simpa using hj), mul_zero]
    have h3 : ∑ j : S, C k j * x j = (block C S * B) ⟨k, hk⟩ b := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [hx]; rfl
    rw [h1, h3, hm, Matrix.one_apply]
    by_cases hkb : k = b
    · simp [hkb]
    · have : (⟨k, hk⟩ : S) ≠ b := fun e => hkb (congrArg Subtype.val e)
      simp [hkb, this]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]
    exact le_rfl

/-- Type A from the solutions of the equations of the block. -/
theorem typeA_of_solve {S : Set (Fin n)} (h0 : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ C i j)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x : Fin n → ℚ, (∀ k, k ∉ S → x k = 0) →
      (∀ k ∈ S, ∑ j, C k j * x j = if k = b then 1 else 0) → x a ≤ 0) : TypeA C S :=
  ⟨fun i j => h0 i i.2 j j.2, fun a b hab => block_inv_nonpos _ _ h a b hab⟩

end CovarianceBlocksPortfolioReentry
