/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CovarianceBlocksPortfolioReentry.Lcp
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt

/-!
# Optimal portfolios along the parameter

Let `C` be a positive definite rational matrix, and let the scales be positive rational numbers
and the returns rational. The first-order conditions are necessary and sufficient, the optimal
portfolio `w` is a continuous function of `t`, and a set of held assets with strictly positive
gaps outside it persists near the parameter. For `t > 0` the vector `D w / t` solves the problem
without the budget constraint for the data `(μᵢ + u) / dᵢ` with some real `u`. These data move
along a line as `t` changes.
-/

@[expose] public section

namespace CovarianceBlocksPortfolioReentry

open Matrix Filter Topology

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {d mu : Fin n → ℚ}

/-- The real form of a rational matrix. -/
local notation:max "ℛ" C:max => Matrix.map C (fun q : ℚ => (q : ℝ))

/-- The product with `D C D` in terms of `C`. -/
theorem scaledCov_mulVec (C : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (w : Fin n → ℝ)
    (i : Fin n) :
    ((scaledCov C d) *ᵥ w) i = d i * (ℛ C *ᵥ fun j => (d j : ℝ) * w j) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, scaledCov, Matrix.of_apply,
    Matrix.map_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The marginal value `(Qw)ᵢ - t μᵢ` minus its average over the portfolio `w`. -/
noncomputable def gap (C : Matrix (Fin n) (Fin n) ℚ) (d mu : Fin n → ℚ) (t : ℝ)
    (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((scaledCov C d) *ᵥ w) i - t * mu i - ∑ k, w k * (((scaledCov C d) *ᵥ w) k - t * mu k)

/-- The variational inequality at an optimal portfolio. -/
theorem IsOptimal.variational (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {t : ℝ}
    {w : Fin n → ℝ} (h : IsOptimal C d mu t w) {y : Fin n → ℝ} (hy : IsPortfolio y) :
    0 ≤ ∑ i, (y i - w i) * (((scaledCov C d) *ᵥ w) i - t * mu i) := by
  by_contra hneg
  push Not at hneg
  set G := ∑ i, (y i - w i) * (((scaledCov C d) *ᵥ w) i - t * mu i) with hG
  set q := (y - w) ⬝ᵥ (scaledCov C d) *ᵥ (y - w) with hq
  have hq0 : 0 ≤ q := scaledCov_nonneg hC hd _
  have hstep : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ s * G + s ^ 2 / 2 * q := by
    intro s hs0 hs1
    have hp : IsPortfolio (w + s • (y - w)) := by
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := h.1.1 i
        have h2 := hy.1 i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        nlinarith [mul_nonneg hs0 h2, mul_nonneg (sub_nonneg.2 hs1) h1]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h.1.2, hy.2]
        ring
    have h1 := h.2 _ hp
    have hcomm := scaledCov_comm hC d w (y - w)
    have hG' : G = (y - w) ⬝ᵥ (scaledCov C d) *ᵥ w - t * ((fun i => (mu i : ℝ)) ⬝ᵥ (y - w)) := by
      rw [hG]
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [objective_eq, objective_eq] at h1
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
    rw [hcomm, ← hq] at h1
    rw [hG']
    nlinarith
  have hq1 : 0 < q + 1 := by linarith
  rcases le_total (-G / (q + 1)) 1 with hs | hs
  · have h1 := hstep (-G / (q + 1)) (div_nonneg (by linarith) hq1.le) hs
    have h2 : -G / (q + 1) * G + (-G / (q + 1)) ^ 2 / 2 * q =
        -(G ^ 2 * (q + 2)) / (2 * (q + 1) ^ 2) := by
      field_simp
      ring
    rw [h2] at h1
    have h3 : 0 < G ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) :=
      div_pos (mul_pos (by nlinarith [mul_pos_of_neg_of_neg hneg hneg]) (by linarith))
        (by positivity)
    rw [neg_div] at h1
    linarith
  · have h1 := hstep 1 zero_le_one le_rfl
    rw [le_div_iff₀ hq1] at hs
    nlinarith

/-- The first-order conditions at an optimal portfolio. -/
theorem IsOptimal.kkt (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {t : ℝ} {w : Fin n → ℝ}
    (h : IsOptimal C d mu t w) :
    (∀ i, 0 ≤ gap C d mu t w i) ∧ ∀ i, w i * gap C d mu t w i = 0 := by
  have h1 : ∀ i, 0 ≤ gap C d mu t w i := by
    intro i
    have hp : IsPortfolio (Pi.single i (1 : ℝ)) := by
      refine ⟨fun k => ?_, by simp⟩
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    have := h.variational hC hd hp
    simpa [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, gap] using this
  refine ⟨h1, ?_⟩
  have h2 : ∑ i, w i * gap C d mu t w i = 0 := by
    simp only [gap, mul_sub (w _) (_ - _) _, Finset.sum_sub_distrib, ← Finset.sum_mul, h.1.2]
    ring
  intro i
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (h.1.1 k) (h1 k)).1 h2 i
    (Finset.mem_univ i)

/-- If the first-order conditions hold with some multiplier, then the gap is computed with
that multiplier. -/
theorem gap_eq_of_mult {t u : ℝ} {w : Fin n → ℝ} (hw : ∑ i, w i = 1)
    (hs : ∀ i, w i * (((scaledCov C d) *ᵥ w) i - t * mu i - u) = 0) (i : Fin n) :
    gap C d mu t w i = ((scaledCov C d) *ᵥ w) i - t * mu i - u := by
  have h : ∑ k, w k * (((scaledCov C d) *ᵥ w) k - t * mu k - u) = 0 :=
    Finset.sum_eq_zero fun k _ => hs k
  simp only [mul_sub (w _) (_ - _) _, Finset.sum_sub_distrib, ← Finset.sum_mul, hw] at h
  rw [gap]
  linarith

/-- For `t > 0` and an optimal portfolio `w`, the vector `D w / t` solves the problem without the
budget constraint for the data `(μᵢ + u) / dᵢ` with some real `u`. -/
theorem IsOptimal.exists_sol (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {t : ℝ} (ht : 0 < t)
    {w : Fin n → ℝ} (h : IsOptimal C d mu t w) :
    ∃ u : ℝ, IsSol (ℛ C) (fun i => ((mu i : ℝ) + u) / d i) (fun i => (d i : ℝ) * w i / t) ∧
      ∀ i, (ℛ C *ᵥ fun i => (d i : ℝ) * w i / t) i - ((mu i : ℝ) + u) / d i =
        gap C d mu t w i / (d i * t) := by
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  obtain ⟨h1, h2⟩ := h.kkt hC hd
  set u := (∑ k, w k * (((scaledCov C d) *ᵥ w) k - t * mu k)) / t with hu
  have key : ∀ i, (ℛ C *ᵥ fun i => (d i : ℝ) * w i / t) i - ((mu i : ℝ) + u) / d i =
      gap C d mu t w i / (d i * t) := by
    intro i
    have e : (fun i => (d i : ℝ) * w i / t) = t⁻¹ • fun i => (d i : ℝ) * w i := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hi := (hdr i).ne'
    rw [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, gap, scaledCov_mulVec, hu]
    field_simp
    ring
  refine ⟨u, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, key⟩
  · exact div_nonneg (mul_nonneg (hdr i).le (h.1.1 i)) ht.le
  · rw [← sub_nonneg, key]
    exact div_nonneg (h1 i) (mul_pos (hdr i) ht).le
  · rw [key]
    have : (d i : ℝ) * w i / t * (gap C d mu t w i / (d i * t)) =
        (w i * gap C d mu t w i) * (d i / t / (d i * t)) := by ring
    rw [this, h2, zero_mul]

/-- The total weight of the rescaled portfolio. -/
theorem sum_rescaled (hd : ∀ i, 0 < d i) {t : ℝ} {w : Fin n → ℝ} (hw : ∑ i, w i = 1) :
    ∑ i, (d i : ℝ) * w i / t / d i = 1 / t := by
  rw [← hw, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd i).ne'
  field_simp

/-- A nonzero solution of the problem without the budget constraint gives an optimal
portfolio. -/
theorem IsSol.isOptimal (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {u m : ℝ} {x : Fin n → ℝ}
    (h : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u) / d i) x) (hm : ∑ i, x i / d i = m)
    (hm0 : 0 < m) :
    IsOptimal C d mu (1 / m) (fun i => x i / d i / m) ∧
      ∀ i, gap C d mu (1 / m) (fun i => x i / d i / m) i =
        d i / m * ((ℛ C *ᵥ x) i - ((mu i : ℝ) + u) / d i) := by
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  have key : ∀ i, ((scaledCov C d) *ᵥ fun i => x i / d i / m) i - 1 / m * mu i - u / m =
      d i / m * ((ℛ C *ᵥ x) i - ((mu i : ℝ) + u) / d i) := by
    intro i
    have e : (fun j => (d j : ℝ) * (x j / d j / m)) = m⁻¹ • x := by
      funext k
      have hk := (hdr k).ne'
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have hi := (hdr i).ne'
    rw [scaledCov_mulVec, e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hw : IsPortfolio fun i => x i / d i / m :=
    ⟨fun i => div_nonneg (div_nonneg (h.1 i) (hdr i).le) hm0.le, by
      rw [← Finset.sum_div, hm, div_self hm0.ne']⟩
  have hs : ∀ i, x i / d i / m *
      (((scaledCov C d) *ᵥ fun i => x i / d i / m) i - 1 / m * mu i - u / m) = 0 := by
    intro i
    rw [key]
    have : x i / d i / m * (d i / m * ((ℛ C *ᵥ x) i - ((mu i : ℝ) + u) / d i)) =
        (x i * ((ℛ C *ᵥ x) i - ((mu i : ℝ) + u) / d i)) * (1 / d i / m * (d i / m)) := by ring
    rw [this, h.2.2 i, zero_mul]
  refine ⟨isOptimal_of_kkt hC hd mu (1 / m) _ (u / m) hw (fun i => ?_) hs, fun i => ?_⟩
  · rw [key]
    exact mul_nonneg (div_nonneg (hdr i).le hm0.le) (sub_nonneg.2 (h.2.1 i))
  · rw [gap_eq_of_mult hw.2 hs, key]

/-- A larger total weight belongs to a larger parameter `u`. -/
theorem param_lt_of_mass_lt (hC : (ℛ C).PosDef) {u u' : ℝ}
    {x x' : Fin n → ℝ} (h : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u) / d i) x)
    (h' : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u') / d i) x')
    (hm : ∑ i, x i / d i < ∑ i, x' i / d i) : u < u' := by
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with rfl | hlt
  · rw [IsSol.unique hC h h'] at hm
    exact lt_irrefl _ hm
  · have h1 := h.mono_pairing hC h'
    have h2 : ∑ i, (((mu i : ℝ) + u') / d i - ((mu i : ℝ) + u) / d i) * (x' i - x i) =
        (u' - u) * (∑ i, x' i / d i - ∑ i, x i / d i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    nlinarith

/-- Distinct solutions on the line have distinct total weights, in the order of `u`. -/
theorem mass_lt_of_param_lt (hC : (ℛ C).PosDef) {u u' : ℝ}
    {x x' : Fin n → ℝ} (h : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u) / d i) x)
    (h' : IsSol (ℛ C) (fun i => ((mu i : ℝ) + u') / d i) x') (hu : u < u') (hne : x ≠ x') :
    ∑ i, x i / d i < ∑ i, x' i / d i := by
  have hpos : 0 < ∑ i, (x' - x) i * (ℛ C *ᵥ (x' - x)) i := by
    rcases (quad_nonneg hC (x' - x)).lt_or_eq with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.1 (eq_zero_of_quad hC h0.ge)).symm hne
  have h1 : ∑ i, (x' - x) i * (ℛ C *ᵥ (x' - x)) i ≤
      ∑ i, (((mu i : ℝ) + u') / d i - ((mu i : ℝ) + u) / d i) * (x' i - x i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    nlinarith [mul_nonneg (h.1 i) (sub_nonneg.2 (h'.2.1 i)),
      mul_nonneg (h'.1 i) (sub_nonneg.2 (h.2.1 i)), h.2.2 i, h'.2.2 i]
  have h2 : ∑ i, (((mu i : ℝ) + u') / d i - ((mu i : ℝ) + u) / d i) * (x' i - x i) =
      (u' - u) * (∑ i, x' i / d i - ∑ i, x i / d i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  have h3 := hpos.trans_le h1
  have := (mul_pos_iff_of_pos_left (sub_pos.2 hu)).1 h3
  linarith

/-- The optimal portfolio is a continuous function of the parameter. -/
theorem continuous_path (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {w : ℝ → Fin n → ℝ}
    (hw : ∀ t, IsOptimal C d mu t (w t)) : Continuous w := by
  have hle : ∀ t i, w t i ≤ 1 := fun t i =>
    (Finset.single_le_sum (fun j _ => (hw t).1.1 j) (Finset.mem_univ i)).trans (hw t).1.2.le
  refine continuous_pi fun i => continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨c, hc, hb⟩ := exists_coord_bound (scaledCov_posDef hC hd) i
  set M : ℝ := ∑ k, |(mu k : ℝ)| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have key : ∀ s, (w s i - w t i) ^ 2 ≤ c * (|s - t| * M) := by
    intro s
    refine (hb (w s - w t)).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    have h1 := (hw t).variational hC hd (hw s).1
    have h2 := (hw s).variational hC hd (hw t).1
    have h3 : ∑ k, (w s - w t) k * ((scaledCov C d) *ᵥ (w s - w t)) k ≤
        ∑ k, (s - t) * (mu k * (w s k - w t k)) := by
      have e : ∑ k, (w s - w t) k * ((scaledCov C d) *ᵥ (w s - w t)) k =
          ∑ k, (s - t) * (mu k * (w s k - w t k)) -
          ∑ k, (w s k - w t k) * (((scaledCov C d) *ᵥ w t) k - t * mu k) -
          ∑ k, (w t k - w s k) * (((scaledCov C d) *ᵥ w s) k - s * mu k) := by
        rw [Matrix.mulVec_sub]
        simp only [← Finset.sum_sub_distrib, Pi.sub_apply]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    refine h3.trans ?_
    rw [hM, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [hle t k, (hw s).1.1 k]
    · linarith [hle s k, (hw t).1.1 k]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s : ℝ => Real.sqrt (c * (|s - t| * M))) (𝓝 t) (𝓝 0) := by
    have hcont : Continuous fun s : ℝ => Real.sqrt (c * (|s - t| * M)) := by fun_prop
    simpa using hcont.tendsto t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hlim
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (key s)

/-- The gap is a continuous function of the parameter. -/
theorem continuous_gap {w : ℝ → Fin n → ℝ} (hw : Continuous w) (i : Fin n) :
    Continuous fun t => gap C d mu t (w t) i := by
  have h1 : ∀ k, Continuous fun t => ((scaledCov C d) *ᵥ w t) k := fun k =>
    (continuous_apply k).comp (Continuous.matrix_mulVec continuous_const hw)
  have h2 : ∀ k, Continuous fun t => w t k := fun k => (continuous_apply k).comp hw
  unfold gap
  exact ((h1 i).sub (continuous_id.mul continuous_const)).sub
    (continuous_finsetSum _ fun k _ => (h2 k).mul ((h1 k).sub (continuous_id.mul continuous_const)))

/-- There is a path of optimal portfolios. -/
theorem exists_path (hn : 0 < n) (C : Matrix (Fin n) (Fin n) ℚ) (d mu : Fin n → ℚ) :
    ∃ w : ℝ → Fin n → ℝ, ∀ t, IsOptimal C d mu t (w t) :=
  ⟨fun t => (exists_isOptimal hn C d mu t).choose,
    fun t => (exists_isOptimal hn C d mu t).choose_spec⟩

/-- A set of held assets with strictly positive gaps outside it persists nearby. -/
theorem eventually_isHeldSet (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {w : ℝ → Fin n → ℝ}
    (hw : ∀ t, IsOptimal C d mu t (w t)) {t₀ : ℝ} {S : Finset (Fin n)}
    (h1 : ∀ i ∈ S, 0 < w t₀ i) (h2 : ∀ i, i ∉ S → 0 < gap C d mu t₀ (w t₀) i) :
    ∀ᶠ t in 𝓝 t₀, IsHeldSet C d mu t S := by
  have hc := continuous_path hC hd hw
  have a1 : ∀ᶠ t in 𝓝 t₀, ∀ i ∈ S, 0 < w t i := by
    rw [Filter.eventually_all_finset]
    exact fun i hi =>
      ((continuous_apply i).comp hc).continuousAt.eventually_const_lt (h1 i hi)
  have a2 : ∀ᶠ t in 𝓝 t₀, ∀ i, i ∉ S → 0 < gap C d mu t (w t) i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ S
    · exact Filter.Eventually.of_forall fun _ hi' => absurd hi hi'
    · filter_upwards [(continuous_gap hc i).continuousAt.eventually_const_lt (h2 i hi)] with t ht _
        using ht
  filter_upwards [a1, a2] with t a1 a2
  refine ⟨w t, hw t, fun i => ⟨a1 i, fun hp => ?_⟩⟩
  by_contra hi
  have := ((hw t).kkt hC hd).2 i
  exact absurd this (mul_pos hp (a2 i hi)).ne'

/-- A strict solution of the problem without the budget constraint gives a set of held assets
that persists near the corresponding parameter. -/
theorem IsStrictSol.eventually_isHeldSet (hC : (ℛ C).PosDef) (hd : ∀ i, 0 < d i) {u m : ℝ}
    {x : Fin n → ℝ} {S : Finset (Fin n)}
    (h : IsStrictSol (ℛ C) (fun i => ((mu i : ℝ) + u) / d i) S x)
    (hm : ∑ i, x i / d i = m) (hm0 : 0 < m) :
    ∀ᶠ t in 𝓝 (1 / m), IsHeldSet C d mu t S := by
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hm
      exact absurd hm hm0.ne
    · exact hn
  obtain ⟨w, hw⟩ := exists_path hn C d mu
  obtain ⟨ho, hg⟩ := h.isSol.isOptimal hC hd hm hm0
  have e := isOptimal_unique hC hd (hw (1 / m)) ho
  refine CovarianceBlocksPortfolioReentry.eventually_isHeldSet hC hd hw (fun i hi => ?_) fun i hi => ?_
  · rw [e]
    exact div_pos (div_pos (h.1 i hi) (hdr i)) hm0
  · rw [e, hg]
    exact mul_pos (div_pos (hdr i) hm0) (sub_pos.2 (h.2.2.2 i hi))

/-- A strict solution with at least one positive coordinate has positive total weight. -/
theorem IsStrictSol.mass_pos {A : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < d i)
    {q x : Fin n → ℝ} {S : Finset (Fin n)} (h : IsStrictSol A q S x) (hS : S.Nonempty) :
    0 < ∑ i, x i / d i := by
  have hdr : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd i
  obtain ⟨i, hi⟩ := hS
  exact Finset.sum_pos' (fun k _ => div_nonneg (h.isSol.1 k) (hdr k).le)
    ⟨i, Finset.mem_univ i, div_pos (h.1 i hi) (hdr i)⟩

/-- Three persistent sets at increasing parameters, the first and third with the asset `i` and
the second without it, give re-entry. -/
theorem reEnters_of_eventually {i : Fin n} {t₁ t₂ t₃ : ℝ} {S₁ S₂ S₃ : Finset (Fin n)}
    (h0 : 0 < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h1 : ∀ᶠ t in 𝓝 t₁, IsHeldSet C d mu t S₁) (h2 : ∀ᶠ t in 𝓝 t₂, IsHeldSet C d mu t S₂)
    (h3 : ∀ᶠ t in 𝓝 t₃, IsHeldSet C d mu t S₃) (i1 : i ∈ S₁) (i2 : i ∉ S₂) (i3 : i ∈ S₃) :
    ReEnters C d mu i := by
  obtain ⟨e₁, he₁, H1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨e₂, he₂, H2⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨e₃, he₃, H3⟩ := Metric.eventually_nhds_iff.1 h3
  have p1 : 0 < min e₁ (t₂ - t₁) := lt_min he₁ (by linarith)
  have p2 : 0 < min e₂ (t₃ - t₂) := lt_min he₂ (by linarith)
  refine ⟨t₁, t₁ + min e₁ (t₂ - t₁), t₂, t₂ + min e₂ (t₃ - t₂), t₃, t₃ + e₃, h0, by linarith,
    by linarith [min_le_right e₁ (t₂ - t₁)], by linarith,
    by linarith [min_le_right e₂ (t₃ - t₂)], by linarith, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · refine (H1 ?_).exists_pos i1
    rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
    linarith [ht.2, min_le_left e₁ (t₂ - t₁)]
  · refine (H2 ?_).exists_eq_zero i2
    rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
    linarith [ht.2, min_le_left e₂ (t₃ - t₂)]
  · refine (H3 ?_).exists_pos i3
    rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
    linarith [ht.2]

end CovarianceBlocksPortfolioReentry
