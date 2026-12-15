import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Differentiating the convolution equation on the positive half-line. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace LargeSieve

variable {κ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The interval convolution kills every nonzero atom on the positive half-line. -/
theorem law_null_singletons (hs : ∀ᵐ x ∂μ, 0 ≤ x) (hz : μ {0} = 0)
    (hc : μ.withDensity ENNReal.ofReal =
      ENNReal.ofReal κ • (μ.conv (volume.restrict (Ioc 0 1)))) : NullSingletonClass μ := by
  constructor
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact measure_mono_null (singleton_subset_iff.mpr (not_le.mpr hx)) (ae_iff.mp hs)
  · exact hz
  have h : (μ.conv (volume.restrict (Ioc 0 1))) {x} = 0 := by
    rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton x),
      Measure.prod_apply (measurable_add (measurableSet_singleton x))]
    have he (y : ℝ) : Prod.mk y ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' {x}) = {x-y} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    simp [he]
  have he := congrArg (fun ν : Measure ℝ => ν {x}) hc
  rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton, smul_apply, h,
    smul_zero, mul_eq_zero] at he
  exact he.resolve_left (ENNReal.ofReal_pos.mpr hx).ne'

theorem continuous_strict_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (fun v => μ.real (Iio v)) := by
  have he : (fun v => μ.real (Iio v)) = (fun v => ∫ x, (Iio v).indicator 1 x ∂μ) := by
    ext v
    exact (integral_indicator_one measurableSet_Iio).symm
  rw [he, continuous_iff_continuousAt]
  intro v
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun _ => (stronglyMeasurable_const.indicator measurableSet_Iio).aestronglyMeasurable)
    (Eventually.of_forall fun u => Eventually.of_forall fun x => ?_)
    (integrable_const _) ?_
  · by_cases hx : x < u <;> simp [Set.indicator, hx]
  filter_upwards [μ.ae_ne v] with x hx
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [lt_mem_nhds h] with u hu
    simp [Set.indicator, h, show x < u from hu]
  · filter_upwards [gt_mem_nhds h] with u hu
    simp [Set.indicator, not_lt.mpr h.le, not_lt.mpr (le_of_lt (show u < x from hu))]

private theorem weighted_cdf_eq (hk : 0 ≤ κ) (hc : μ.withDensity ENNReal.ofReal =
    ENNReal.ofReal κ • (μ.conv (volume.restrict (Ioc 0 1)))) (v : ℝ) :
    (μ.withDensity ENNReal.ofReal).real (Iio v) = κ * ∫ x in v-1..v, μ.real (Iio x) := by
  have he (y : ℝ) : (fun x => (x, y)) ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Iio v) =
      Iio (v-y) := by
    ext x
    change x + y < v ↔ x < v-y
    rw [lt_sub_iff_add_lt]
  have hmeas : Measurable (fun y : ℝ => μ (Iio (v-y))) := by
    have hm : Monotone (fun x : ℝ => μ (Iio x)) := fun _ _ h => measure_mono (Iio_subset_Iio h)
    exact hm.measurable.comp (measurable_const.sub measurable_id)
  have hint := integral_toReal (μ := volume.restrict (Ioc (0 : ℝ) 1)) hmeas.aemeasurable
    (Eventually.of_forall fun x => measure_lt_top μ (Iio (v-x)))
  rw [hc, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    Measure.conv, Measure.map_apply measurable_add measurableSet_Iio,
    Measure.prod_apply_symm (measurable_add measurableSet_Iio)]
  simp only [he, ← hint, ENNReal.toReal_ofReal hk]
  have hi := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun x => μ.real (Iio x)) v
  rw [sub_zero, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi
  exact congrArg (fun r : ℝ => κ * r) hi

private theorem weighted_cdf_deriv (hk : 0 ≤ κ) (hc : μ.withDensity ENNReal.ofReal =
    ENNReal.ofReal κ • (μ.conv (volume.restrict (Ioc 0 1)))) [NullSingletonClass μ] (v : ℝ) :
    HasDerivAt (fun x => (μ.withDensity ENNReal.ofReal).real (Iio x))
      (κ * (μ.real (Iio v) - μ.real (Iio (v-1)))) v := by
  let F := fun x => μ.real (Iio x)
  let H := fun u => ∫ x in (0 : ℝ)..u, F x
  have hF : Continuous F := continuous_strict_cdf μ
  have hH (x : ℝ) : HasDerivAt H (F x) x := intervalIntegral.integral_hasDerivAt_right
    (hF.intervalIntegrable _ _) hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have he : (fun x => (μ.withDensity ENNReal.ofReal).real (Iio x)) =
      (fun x => κ * (H x - H (x - 1))) := by
    funext x
    rw [weighted_cdf_eq hk hc]
    exact congrArg (fun r : ℝ => κ*r) (intervalIntegral.integral_interval_sub_left
      (hF.intervalIntegrable 0 x) (hF.intervalIntegrable 0 (x-1))).symm
  rw [he]
  have hsub := (hH (v-1)).comp v ((hasDerivAt_id' v).sub_const 1)
  rw [mul_one] at hsub
  exact ((hH v).sub hsub).const_mul κ

private theorem slope_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsFiniteMeasure (μ.withDensity ENNReal.ofReal)] {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let F := fun x => μ.real (Iio x)
    let G := fun x => (μ.withDensity ENNReal.ofReal).real (Iio x)
    slope G a b / b ≤ slope F a b ∧ slope F a b ≤ slope G a b / a := by
  let S := Iio b \ Iio a
  have hS : MeasurableSet S := measurableSet_Iio.diff measurableSet_Iio
  have hlow : ENNReal.ofReal a * μ S ≤ μ.withDensity ENNReal.ofReal S := by
    rw [withDensity_apply _ hS, ← setLIntegral_const]
    exact setLIntegral_mono' hS (fun _ h => ENNReal.ofReal_le_ofReal (le_of_not_gt h.2))
  have hupp : μ.withDensity ENNReal.ofReal S ≤ ENNReal.ofReal b * μ S := by
    rw [withDensity_apply _ hS, ← setLIntegral_const]
    exact setLIntegral_mono' hS (fun _ h => ENNReal.ofReal_le_ofReal (le_of_lt h.1))
  have hb := ha.trans hab
  have hlo : a * μ.real S ≤ (μ.withDensity ENNReal.ofReal).real S := by
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] using
      ENNReal.toReal_mono (measure_ne_top _ _) hlow
  have hup : (μ.withDensity ENNReal.ofReal).real S ≤ b * μ.real S := by
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le] using
      ENNReal.toReal_mono (by finiteness) hupp
  dsimp only
  rw [slope_def_field, slope_def_field,
    ← measureReal_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio,
    ← measureReal_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio,
    div_le_iff₀ hb, le_div_iff₀ ha, div_mul_eq_mul_div, div_mul_eq_mul_div]
  constructor
  · exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact hup) (sub_nonneg.mpr hab.le)
  · exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact hlo) (sub_nonneg.mpr hab.le)

/-- The delay equation for the strict CDF, including the point `v = 1`. -/
theorem law_strict_cdf_deriv (hk : 0 ≤ κ) (hs : ∀ᵐ x ∂μ, 0 ≤ x) (hz : μ {0} = 0)
    (hc : μ.withDensity ENNReal.ofReal =
      ENNReal.ofReal κ • (μ.conv (volume.restrict (Ioc 0 1)))) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x => μ.real (Iio x))
      (κ * (μ.real (Iio v) - μ.real (Iio (v-1))) / v) v := by
  have hμ := law_null_singletons hs hz hc
  have hfinite : IsFiniteMeasure (μ.withDensity ENNReal.ofReal) := by
    rw [hc]
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let F := fun x => μ.real (Iio x)
  let G := fun x => (μ.withDensity ENNReal.ofReal).real (Iio x)
  have ht := (weighted_cdf_deriv hk hc v).tendsto_slope
  have hid : Tendsto id (𝓝[≠] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlo := ht.div ((tendsto_const_nhds (x := v)).max hid) (by simpa using hv.ne')
  have hup := ht.div ((tendsto_const_nhds (x := v)).min hid) (by simpa using hv.ne')
  rw [max_self] at hlo
  rw [min_self] at hup
  have hb : ∀ᶠ x in 𝓝[≠] v,
      slope G v x / max v x ≤ slope F v x ∧ slope F v x ≤ slope G v x / min v x := by
    filter_upwards [self_mem_nhdsWithin, hid.eventually (lt_mem_nhds hv)] with x hx hx0
    rcases lt_or_gt_of_ne (show x ≠ v from hx) with h | h
    · rw [max_eq_left h.le, min_eq_right h.le, slope_comm G, slope_comm F]
      exact slope_bounds μ hx0 h
    · rw [max_eq_right h.le, min_eq_left h.le]
      exact slope_bounds μ hv h
  exact hasDerivAt_iff_tendsto_slope.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2))

end LargeSieve
