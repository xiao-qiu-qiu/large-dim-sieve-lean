import LawExists

/-! Chernoff bounds for the two tails, including the closed right endpoint. -/

namespace LargeSieve.Ratio
open MeasureTheory Set Real

private lemma kernel_le {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y in (0 : ℝ)..1, (exp (-t * y) - 1) / y) ≤ -t + t ^ 2 := by
  let f := fun y : ℝ => (exp (-t * y) - 1) / y
  have hb (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) : |f y - -t| ≤ t ^ 2 := by
    have hy0 : 0 < y := hy.1
    have hty : |-t * y| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hy0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy.2).trans ht
    unfold f
    rw [div_sub' hy0.ne', mul_comm y (-t), abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
    refine (abs_exp_sub_one_sub_id_le hty).trans ?_
    rw [mul_pow, neg_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hy0.le hy.2 (by decide)) (sq_nonneg _)
  have hi : IntegrableOn f (Ioc 0 1) := by
    have hc : IntegrableOn (fun _ : ℝ => t ^ 2 + |t|) (Ioc 0 1) :=
      integrableOn_const (by simp)
    have hm : Measurable f := by unfold f; fun_prop
    refine hc.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_eq_abs]
    have h := abs_sub_le (f y) (-t) 0
    simp only [sub_zero, abs_neg] at h
    exact h.trans (add_le_add (hb y hy) le_rfl)
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ ≤ ∫ _y in Ioc (0 : ℝ) 1, -t + t ^ 2 := by
      apply integral_mono_ae hi (integrableOn_const (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      change f y ≤ _
      linarith only [(abs_le.mp (hb y hy)).2]
    _ = _ := by rw [setIntegral_const, volume_real_Ioc_of_le zero_le_one]; simp

variable {κ : ℝ} {μ : Measure ℝ}

private theorem chernoff (h : Law κ μ) (hk : 1 ≤ κ) {t : ℝ} (ht : |t| ≤ 1)
    (ht2 : κ * t ^ 2 = 1) (x : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hx : ∀ y ∈ s, -t * x ≤ -t * y) :
    μ.real s ≤ exp (1 + t * (x - κ)) := by
  let _ := h.prob
  have hind : Integrable (s.indicator (fun _ : ℝ => exp (-t * x))) μ :=
    (integrable_const _).indicator hs
  apply le_of_mul_le_mul_right _ (exp_pos (-t * x))
  calc
    _ = ∫ y, s.indicator (fun _ : ℝ => exp (-t * x)) y ∂μ := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y, exp (-t * y) ∂μ := by
      apply integral_mono hind (h.integrable t)
      intro y
      by_cases hy : y ∈ s
      · rw [indicator_of_mem hy]
        exact exp_le_exp.mpr (hx y hy)
      · rw [indicator_of_notMem hy]
        exact (exp_pos _).le
    _ ≤ _ := by
      rw [h.transform, ← exp_add, exp_le_exp]
      linarith only [ht2, mul_le_mul_of_nonneg_left (kernel_le ht) (zero_le_one.trans hk)]

theorem min_tail (h : Law κ μ) (hk : 1 ≤ κ) (x : ℝ) :
    min (μ.real (Iio x)) (1 - μ.real (Iio x)) ≤ exp (1 - |(x - κ) / √κ|) := by
  let _ := h.prob
  have hk0 := zero_lt_one.trans_le hk
  have hr := sqrt_pos.mpr hk0
  have ht : |(√κ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hr)]
    exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr hk)
  have ht2 : κ * ((√κ)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, sq_sqrt hk0.le, mul_inv_cancel₀ hk0.ne']
  rcases le_total x κ with hx | hx
  · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hr.le)]
    refine (min_le_left _ _).trans ?_
    convert chernoff h hk ht ht2 x (Iio x) measurableSet_Iio
      (fun _ hy => mul_le_mul_of_nonpos_left (le_of_lt hy)
        (neg_nonpos.mpr (inv_pos.mpr hr).le)) using 2
    ring
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx) hr.le)]
  refine (min_le_right _ _).trans ?_
  rw [← probReal_compl_eq_one_sub measurableSet_Iio, compl_Iio]
  have ht' : |-(√κ)⁻¹| ≤ 1 := by rwa [abs_neg]
  have ht2' : κ * (-(√κ)⁻¹) ^ 2 = 1 := by rwa [neg_sq]
  convert chernoff h hk ht' ht2' x (Ici x) measurableSet_Ici
    (fun _ hy => mul_le_mul_of_nonneg_left hy (by rw [neg_neg]; positivity)) using 2
  ring

end LargeSieve.Ratio
