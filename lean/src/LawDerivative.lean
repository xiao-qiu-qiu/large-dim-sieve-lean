import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace LargeSieve

private theorem kernel_integrable (s : ℝ) :
    IntegrableOn (fun y : ℝ => (exp (s*y)-1)/y) (Ioc 0 1) := by
  have hconst : IntegrableOn (fun _ : ℝ => |s| * exp (|s| * 1)) (Ioc 0 1) :=
    integrableOn_const (by simp)
  have hm : Measurable (fun y : ℝ => (exp (s*y)-1)/y) := by fun_prop
  refine hconst.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hy0 : 0 < y := hy.1
  have hxy : s*y ≤ |s| * 1 := mul_le_mul (le_abs_self _) hy.2 hy0.le (abs_nonneg _)
  rw [norm_eq_abs, abs_div, abs_of_pos hy0, div_le_iff₀ hy0, abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_right
      ((neg_le_abs s).trans (le_mul_of_one_le_right (abs_nonneg s)
        (one_le_exp_iff.mpr (by positivity : 0 ≤ |s| * 1)))) hy0.le
    linarith [add_one_le_exp (s*y)]
  · have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(s*y))) (exp_pos (s*y)).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self s) (exp_le_exp.mpr hxy) (exp_pos _).le (abs_nonneg s)) hy0.le
    linarith only [h, hh]

private theorem kernel_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y in (0 : ℝ)..1, (exp (s*y)-1)/y)
      (∫ y in (0 : ℝ)..1, exp (t*y)) t := by
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hconst : IntegrableOn (fun _ : ℝ => exp ((|t|+1)*1)) (Ioc 0 1) :=
    integrableOn_const (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y : ℝ => (exp (s*y)-1)/y) (F' := fun s y : ℝ => exp (s*y))
    (Iio_mem_nhds (show t < |t|+1 by linarith [le_abs_self t]))
    (Eventually.of_forall fun s => (kernel_integrable s).aestronglyMeasurable)
    (kernel_integrable t) (by fun_prop) ?_ hconst ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s hs
    rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    exact mul_le_mul (le_of_lt hs) hy.2 hy.1.le (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s _
    have hy0 : 0 < y := hy.1
    simpa [hy0.ne'] using ((((hasDerivAt_id s).mul_const y).exp.sub_const 1).div_const y)

variable {κ : ℝ} {μ : Measure ℝ}

private theorem all_exp_interior (hi : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ) (s : ℝ) :
    s ∈ interior (integrableExpSet id μ) := by
  have he : integrableExpSet id μ = univ := by
    exact eq_univ_of_forall fun t => by simpa [integrableExpSet] using hi (-t)
  simp [he]

theorem laplace_derivative (hi : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ)
    (he : ∀ t : ℝ, (∫ x, exp (-t*x) ∂μ) = exp (κ * ∫ y in (0 : ℝ)..1, (exp (-t*y)-1)/y))
    (t : ℝ) : Integrable (fun x => x * exp (-t*x)) μ ∧
    (∫ x, x * exp (-t*x) ∂μ) = κ * (∫ x, exp (-t*x) ∂μ) * ∫ y in (0 : ℝ)..1, exp (-t*y) := by
  have hmem := all_exp_interior hi (-t)
  refine ⟨by simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1, ?_⟩
  have hm : mgf id μ = fun s => exp (κ * ∫ y in (0 : ℝ)..1, (exp (s*y)-1)/y) := by
    funext s
    simpa [mgf] using he (-s)
  have h := hasDerivAt_mgf hmem
  rw [hm] at h
  refine (h.unique ((kernel_deriv (-t)).const_mul κ).exp).trans ?_
  rw [he]
  ring

/-- Integrate `exp (-u) ≤ (u + 1)⁻¹` to bound the transform at positive arguments. -/
theorem laplace_bound (hk : 1 ≤ κ) {t : ℝ} (ht : 0 < t) :
    exp (κ * ∫ y in (0 : ℝ)..1, (exp (-t*y)-1)/y) ≤ (t+1)⁻¹ := by
  have hi : IntervalIntegrable (fun y : ℝ => -t * (t*y+1)⁻¹) volume 0 1 := by
    have hcont : Continuous (fun y : ℝ => t*y+1) := by fun_prop
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (hcont.continuousOn.inv₀ ?_))
    rw [uIcc_of_le zero_le_one]
    exact fun y hy => (add_pos_of_nonneg_of_pos (mul_nonneg ht.le hy.1) zero_lt_one).ne'
  have hbound : (∫ y in (0 : ℝ)..1, (exp (-t*y)-1)/y) ≤ -log (t+1) := by
    calc
      _ ≤ ∫ y in (0 : ℝ)..1, -t * (t*y+1)⁻¹ := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        apply integral_mono_ae (kernel_integrable (-t)) (hi.def' |>.mono_set Ioc_subset_uIoc)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hy0 : 0 < y := hy.1
        have hu : 0 < t*y+1 := by positivity
        rw [div_le_iff₀ hy0, neg_mul, exp_neg]
        have he := inv_anti₀ hu (add_one_le_exp (t*y))
        refine (sub_le_sub he (le_refl (1 : ℝ))).trans ?_
        exact le_of_eq (by field_simp; ring)
      _ = -log (t+1) := by
        rw [intervalIntegral.integral_const_mul, neg_mul,
          intervalIntegral.mul_integral_comp_mul_add (f := fun x : ℝ => x⁻¹), mul_zero, mul_one, zero_add,
          integral_inv_of_pos zero_lt_one (by positivity), div_one]
  rw [← exp_log (show 0 < t+1 by positivity), ← exp_neg, exp_le_exp]
  have hlog : -log (t+1) ≤ 0 := neg_nonpos.mpr (log_nonneg (by linarith))
  exact (mul_le_mul_of_nonneg_left hbound (zero_le_one.trans hk)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonpos_right hk hlog)

private theorem eq_of_real_mgf {ν ρ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hint : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) ν)
    (heq : mgf id ν = mgf id ρ) : ν = ρ := by
  have hzero : ν = 0 ↔ ρ = 0 := by
    have hm := congrFun heq 0
    rw [mgf_zero', mgf_zero'] at hm
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, hm]
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf' heq hzero (all_exp_interior hint z.re)

/-- The size-biased measure is κ times the convolution with Lebesgue measure on `(0,1]`. -/
theorem laplace_convolution [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ x ∂μ, 0 ≤ x)
    (hi : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ)
    (he : ∀ t : ℝ, (∫ x, exp (-t*x) ∂μ) = exp (κ * ∫ y in (0 : ℝ)..1, (exp (-t*y)-1)/y)) :
    μ.withDensity ENNReal.ofReal = ENNReal.ofReal κ • (μ.conv (volume.restrict (Ioc 0 1))) := by
  have hk : 0 ≤ κ := by
    have hm : (∫ x, x ∂μ) = κ := by simpa using (laplace_derivative hi he 0).2
    exact (integral_nonneg_of_ae hnn).trans_eq hm
  have hx : Integrable (fun x : ℝ => x) μ := by simpa using (laplace_derivative hi he 0).1
  have : IsFiniteMeasure (μ.withDensity ENNReal.ofReal) := isFiniteMeasure_withDensity_ofReal hx.2
  have : IsFiniteMeasure (ENNReal.ofReal κ • (μ.conv (volume.restrict (Ioc 0 1)))) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  have hiw (t : ℝ) : Integrable (fun x => exp (-t*x)) (μ.withDensity ENNReal.ofReal) := by
    rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (by simp)]
    refine (laplace_derivative hi he t).1.congr ?_
    filter_upwards [hnn] with x hx0
    rw [ENNReal.toReal_ofReal hx0, smul_eq_mul]
  have hmgf (t : ℝ) : mgf id (μ.withDensity ENNReal.ofReal) t =
      κ * (∫ x, exp (t*x) ∂μ) * ∫ y in (0 : ℝ)..1, exp (t*y) := by
    have h := (laplace_derivative hi he (-t)).2
    simp only [neg_neg] at h
    rw [mgf, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hnn] with x hx0
    rw [ENNReal.toReal_ofReal hx0, smul_eq_mul, id_eq]
  refine eq_of_real_mgf hiw ?_
  funext t
  rw [hmgf, mgf, integral_smul_measure, Measure.conv,
    integral_map (by fun_prop) (by fun_prop), intervalIntegral.integral_of_le (by norm_num)]
  simp only [id_eq, mul_add, exp_add, ENNReal.toReal_ofReal hk, smul_eq_mul]
  rw [integral_prod_mul (fun x => exp (t*x)) (fun y => exp (t*y))]
  ring

end LargeSieve
