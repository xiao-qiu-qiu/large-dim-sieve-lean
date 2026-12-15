import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! The Laplace continuity theorem on the positive half-line for finite atomic laws. -/

open Real Finset Filter MeasureTheory
open scoped Topology

namespace LargeSieve

private theorem exp_neg_mem_unit {x : ℝ} (hx : 0 ≤ x) : exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

private theorem integrable_exp_neg_comp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => f (exp (-x))) μ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const M).mono' (by fun_prop) ?_
  exact hμ.mono fun _ hx => hM _ (exp_neg_mem_unit hx)

variable {ι α : Type*} {l : Filter ι} {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem laplace_poly_tendsto (P : ι → Finset α) (a y : ι → α → ℝ)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (hL : ∀ n : ℕ, Tendsto (fun i => ∑ p ∈ P i, a i p * exp (-(n : ℝ) * y i p)) l
      (𝓝 (∫ x, exp (-(n : ℝ) * x) ∂μ))) (q : Polynomial ℝ) :
    Tendsto (fun i => ∑ p ∈ P i, a i p * q.eval (exp (-y i p))) l
      (𝓝 (∫ x, q.eval (exp (-x)) ∂μ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, mul_add, sum_add_distrib]
    rw [integral_add (integrable_exp_neg_comp hμ p.continuous)
      (integrable_exp_neg_comp hμ q.continuous)]
    exact hp.add hq
  | monomial n c =>
    have he (x : ℝ) : (Polynomial.monomial n c).eval (exp (-x)) = c * exp (-(n : ℝ)*x) := by
      rw [Polynomial.eval_monomial, ← exp_nat_mul, mul_neg, neg_mul]
    simp only [he, integral_const_mul]
    have eq (i : ι) : (∑ p ∈ P i, a i p * (c * exp (-(n : ℝ) * y i p))) =
        c * (∑ p ∈ P i, a i p * exp (-(n : ℝ) * y i p)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp only [eq]
    exact (hL n).const_mul c

/-- Convergence at nonnegative integer Laplace arguments suffices for every continuous
test of `exp (-x)`. The finite atom locations and probabilities may vary with the index. -/
theorem laplace_continuous_tendsto (P : ι → Finset α) (a y : ι → α → ℝ)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (hP : ∀ᶠ i in l, (∑ p ∈ P i, a i p) = 1 ∧ ∀ p ∈ P i, 0 ≤ a i p ∧ 0 ≤ y i p)
    (hL : ∀ n : ℕ, Tendsto (fun i => ∑ p ∈ P i, a i p * exp (-(n : ℝ) * y i p)) l
      (𝓝 (∫ x, exp (-(n : ℝ) * x) ∂μ))) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∑ p ∈ P i, a i p * f (exp (-y i p))) l
      (𝓝 (∫ x, f (exp (-x)) ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn (ε/3) hδ
  have hlim := Metric.tendsto_nhds.mp (laplace_poly_tendsto P a y hμ hL q) (ε/3) hδ
  have herror : |(∫ x, q.eval (exp (-x)) ∂μ) - ∫ x, f (exp (-x)) ∂μ| ≤ ε/3 := by
    rw [← integral_sub (integrable_exp_neg_comp hμ q.continuous) (integrable_exp_neg_comp hμ hf),
      ← Real.norm_eq_abs]
    have hi := norm_integral_le_of_norm_le_const (μ := μ) (C := ε/3)
      (f := fun x => q.eval (exp (-x)) - f (exp (-x))) (hμ.mono fun x hx => by
        rw [Real.norm_eq_abs]
        exact (hq _ (exp_neg_mem_unit hx)).le)
    simpa using hi
  filter_upwards [hP, hlim] with i hi hlimi
  have hsum : |(∑ p ∈ P i, a i p * q.eval (exp (-y i p))) -
      ∑ p ∈ P i, a i p * f (exp (-y i p))| ≤ ε/3 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ P i, a i p * (ε/3) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨ha, hy⟩ := hi.2 p hp
        rw [← mul_sub, abs_mul, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hq _ (exp_neg_mem_unit hy)).le ha
      _ = _ := by rw [← sum_mul, hi.1, one_mul]
  rw [Real.dist_eq, abs_lt] at hlimi ⊢
  rw [abs_le] at hsum herror
  constructor <;> linarith only [hlimi.1, hlimi.2, hsum.1, hsum.2, herror.1, herror.2]

private noncomputable def laplaceRamp (v b : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  min 1 (max 0 (n * (z - v) + b))

private theorem laplaceRamp_continuous (v b : ℝ) (n : ℕ) : Continuous (laplaceRamp v b n) := by
  unfold laplaceRamp
  fun_prop

private theorem laplaceRamp_integral_tendsto (v b : ℝ) (hv : ∀ᵐ x ∂μ, exp (-x) ≠ v) :
    Tendsto (fun n => ∫ x, laplaceRamp v b n (exp (-x)) ∂μ) atTop
      (𝓝 (∫ x, if v < exp (-x) then (1 : ℝ) else 0 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((laplaceRamp_continuous v b n).comp
      (continuous_exp.comp continuous_neg)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ laplaceRamp v b n (exp (-x)) from
      le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  filter_upwards [hv] with x hx
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hx with hx | hx
  · have hc : 0 < v - exp (-x) := sub_pos.mpr hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (b / (v - exp (-x))))] with n hn
    have h : n * (exp (-x) - v) + b ≤ 0 := by linarith [(div_le_iff₀ hc).mp hn]
    simp [laplaceRamp, max_eq_left h, not_lt.mpr hx.le]
  · have hc : 0 < exp (-x) - v := sub_pos.mpr hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((1-b) /
      (exp (-x) - v)))] with n hn
    have h : 1 ≤ n * (exp (-x) - v) + b := by linarith [(div_le_iff₀ hc).mp hn]
    simp [laplaceRamp, min_eq_left (h.trans (le_max_right 0 _)), hx]

private theorem cutoff_iff {x w : ℝ} (hx : 0 ≤ x) :
    x < w ↔ min 1 (exp (-w)) < exp (-x) := by
  rw [min_lt_iff, or_iff_right (not_lt.mpr (exp_neg_mem_unit hx).2), exp_lt_exp, neg_lt_neg_iff]

private theorem laplaceRamp_sandwich {v w x : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (h : |(n : ℝ) * (min 1 (exp (-w)) - v)| < 1) :
    laplaceRamp v (-1) n (exp (-x)) ≤ (if x < w then (1 : ℝ) else 0) ∧
    (if x < w then (1 : ℝ) else 0) ≤ laplaceRamp v 2 n (exp (-x)) := by
  rw [abs_lt] at h
  by_cases hw : min 1 (exp (-w)) < exp (-x)
  · rw [ite_eq_left ((cutoff_iff hx).mpr hw)]
    have he := mul_le_mul_of_nonneg_left hw.le
      (Nat.cast_nonneg (α := ℝ) n)
    exact ⟨min_le_left _ _, le_min le_rfl (le_max_of_le_right (by linarith only [h.1, he]))⟩
  · rw [ite_eq_right (mt (cutoff_iff (w := w) hx).mp hw)]
    have he := mul_le_mul_of_nonneg_left (le_of_not_gt hw)
      (Nat.cast_nonneg (α := ℝ) n)
    exact ⟨min_le_of_right_le (max_le le_rfl (by linarith only [h.2, he])),
      le_min zero_le_one (le_max_left _ _)⟩

/-- A moving cutoff can converge in the compactified coordinate `min 1 (exp (-w))`.
This also covers cutoffs escaping to infinity. -/
theorem laplace_strict_cdf_tendsto (P : ι → Finset α) (a y : ι → α → ℝ)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (hP : ∀ᶠ i in l, (∑ p ∈ P i, a i p) = 1 ∧ ∀ p ∈ P i, 0 ≤ a i p ∧ 0 ≤ y i p)
    (hL : ∀ n : ℕ, Tendsto (fun i => ∑ p ∈ P i, a i p * exp (-(n : ℝ) * y i p)) l
      (𝓝 (∫ x, exp (-(n : ℝ) * x) ∂μ)))
    {v : ℝ} {w : ι → ℝ} (hv : ∀ᵐ x ∂μ, exp (-x) ≠ v)
    (hw : Tendsto (fun i => min 1 (exp (-w i))) l (𝓝 v)) :
    Tendsto (fun i => ∑ p ∈ P i with y i p < w i, a i p) l
      (𝓝 (∫ x, if v < exp (-x) then (1 : ℝ) else 0 ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hi (b : ℝ) := Metric.tendsto_nhds.mp (laplaceRamp_integral_tendsto v b hv)
    (ε/2) (half_pos hε)
  obtain ⟨n, hn₁, hn₂⟩ := ((hi (-1)).and (hi 2)).exists
  have ha (b : ℝ) := Metric.tendsto_nhds.mp
    (laplace_continuous_tendsto P a y hμ hP hL (laplaceRamp_continuous v b n))
    (ε/2) (half_pos hε)
  have hshift : ∀ᶠ i in l, |(n : ℝ) * (min 1 (exp (-w i)) - v)| < 1 := by
    exact (((hw.sub_const v).const_mul (n : ℝ)).abs).eventually
      (gt_mem_nhds (by simp : |(n : ℝ) * (v - v)| < 1))
  filter_upwards [hP, ha (-1), ha 2, hshift] with i hpi hi₁ hi₂ hs
  have hlow : (∑ p ∈ P i, a i p * laplaceRamp v (-1) n (exp (-y i p))) ≤
      ∑ p ∈ P i with y i p < w i, a i p := by
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    simpa only [mul_ite, mul_one, mul_zero] using mul_le_mul_of_nonneg_left
      (laplaceRamp_sandwich (hpi.2 p hp).2 hs).1 (hpi.2 p hp).1
  have hupp : (∑ p ∈ P i with y i p < w i, a i p) ≤
      ∑ p ∈ P i, a i p * laplaceRamp v 2 n (exp (-y i p)) := by
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    simpa only [mul_ite, mul_one, mul_zero] using mul_le_mul_of_nonneg_left
      (laplaceRamp_sandwich (hpi.2 p hp).2 hs).2 (hpi.2 p hp).1
  rw [Real.dist_eq, abs_lt] at hn₁ hn₂ hi₁ hi₂ ⊢
  exact ⟨by linarith only [hn₁.1, hi₁.1, hlow], by linarith only [hn₂.2, hi₂.2, hupp]⟩

theorem compact_cdf_tendsto (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    {v : ℝ} {w : ℕ → ℝ} (hv : ∀ᵐ x ∂μ, exp (-x) ≠ v)
    (hw : Tendsto (fun i => min 1 (exp (-w i))) atTop (𝓝 v)) :
    Tendsto (fun i => μ.real (Set.Iio (w i))) atTop
      (𝓝 (∫ x, if v < exp (-x) then (1 : ℝ) else 0 ∂μ)) := by
  simp_rw [← integral_indicator_one measurableSet_Iio]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun _ => (stronglyMeasurable_const.indicator measurableSet_Iio).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro i
    filter_upwards with x
    by_cases hx : x < w i <;> simp [Set.indicator, hx]
  filter_upwards [hμ, hv] with x hx hne
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hw.eventually (lt_mem_nhds h)] with i hi
    have hxi := mt (cutoff_iff (w := w i) hx).mp (not_lt.mpr (le_of_lt hi))
    simp [Set.indicator, hxi, not_lt.mpr h.le]
  · filter_upwards [hw.eventually (gt_mem_nhds h)] with i hi
    have hxi := (cutoff_iff (w := w i) hx).mpr hi
    simp [Set.indicator, hxi, h]

end LargeSieve
