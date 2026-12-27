/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Path
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Rat

/-!
# Rational returns that avoid finitely many proper subspaces

In every nonempty open set of real data there are rational data outside finitely many given
proper subspaces. The returns can be taken pairwise distinct at the same time.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

variable {n : ℕ}

/-- A nonempty open set contains a rational vector outside finitely many proper subspaces. -/
theorem exists_rat_avoid {ι : Type} [Finite ι] (W : ι → Submodule ℝ (Fin n → ℝ))
    (hW : ∀ i, W i ≠ ⊤) {O : Set (Fin n → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ a : Fin n → ℚ, (fun k => (a k : ℝ)) ∈ O ∧ ∀ i, (fun k => (a k : ℝ)) ∉ W i := by
  have hopen : ∀ i, IsOpen ((W i : Set (Fin n → ℝ))ᶜ) := fun i =>
    (Submodule.closed_of_finiteDimensional (W i)).isOpen_compl
  have hdense : Dense (⋂ i, ((W i : Set (Fin n → ℝ))ᶜ)) := by
    refine dense_iInter_of_isOpen hopen fun i => ?_
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra h
    exact hW i ((W i).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.2 h))
  have hr : DenseRange (Pi.map fun (_ : Fin n) (q : ℚ) => (q : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨a, ha⟩ := hr.exists_mem_open (hO.inter (isOpen_iInter_of_finite hopen))
    (hdense.inter_open_nonempty O hO hne)
  exact ⟨a, ha.1, fun i => Set.mem_iInter.1 ha.2 i⟩

/-- Distinct rational returns whose rescaled values lie in a given nonempty open set and avoid
finitely many proper subspaces. -/
theorem exists_returns {ι : Type} [Finite ι] {d : Fin n → ℚ} (hd : ∀ i, 0 < d i)
    (W : ι → Submodule ℝ (Fin n → ℝ)) (hW : ∀ i, W i ≠ ⊤) {O : Set (Fin n → ℝ)}
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ mu : Fin n → ℚ, Function.Injective mu ∧ (fun k => (mu k : ℝ) / d k) ∈ O ∧
      ∀ i, (fun k => (mu k : ℝ) / d k) ∉ W i := by
  let V : {p : Fin n × Fin n // p.1 ≠ p.2} → Submodule ℝ (Fin n → ℝ) := fun p =>
    LinearMap.ker ((d p.1.1 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p.1.1 -
      (d p.1.2 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p.1.2)
  have hV : ∀ p, V p ≠ ⊤ := by
    intro p h
    have h1 : (Pi.single p.1.1 1 : Fin n → ℝ) ∈ V p := h ▸ Submodule.mem_top
    have hne : p.1.2 ≠ p.1.1 := Ne.symm p.2
    simp only [V, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_eq_mul, mul_one,
      mul_zero, sub_zero] at h1
    exact (hd p.1.1).ne' (by exact_mod_cast h1)
  obtain ⟨a, haO, haW⟩ := exists_rat_avoid (Sum.elim W V)
    (by rintro (i | p); exacts [hW i, hV p]) hO hne
  have e : (fun k => ((d k * a k : ℚ) : ℝ) / d k) = fun k => (a k : ℝ) := by
    funext k
    have : (d k : ℝ) ≠ 0 := by exact_mod_cast (hd k).ne'
    push_cast
    field_simp
  refine ⟨fun k => d k * a k, fun k l hkl => ?_, by rw [e]; exact haO, fun i => ?_⟩
  · by_contra hne
    refine haW (Sum.inr ⟨(k, l), hne⟩) ?_
    simp only [V, Sum.elim_inr, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    have : ((d k * a k : ℚ) : ℝ) = ((d l * a l : ℚ) : ℝ) := by exact_mod_cast hkl
    push_cast at this
    linarith
  · rw [e]
    exact haW (Sum.inl i)

end CovarianceBlocksPortfolioReentry
