import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral

/-! Fourier inversion for a measure with continuous strict CDF. Apply the usual
function inversion theorem to the mass of a translated half-open interval. -/

open MeasureTheory Set Real Filter
open Complex (I)
open scoped FourierTransform Topology

namespace LargeSieve.Density

noncomputable def freq (w : ℝ) : ℝ := 2 * π * w

noncomputable def wave (w x : ℝ) : ℂ := Complex.exp (freq w * (x : ℂ) * I)

noncomputable def spectrum (μ : Measure ℝ) (w : ℝ) : ℂ := charFun μ (-freq w)

@[simp] theorem wave_norm (w x : ℝ) : ‖wave w x‖ = 1 := by
  simp [wave, ← Complex.ofReal_mul]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem spectrum_continuous : Continuous (spectrum μ) :=
  continuous_charFun.comp (show Continuous (fun w => -freq w) by unfold freq; fun_prop)

private noncomputable def window (a b : ℝ) (x : ℝ) : ℂ :=
  (Ico a b).indicator (fun _ => (1 : ℂ)) x

private theorem window_integrable (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ => window a b (z.2 - z.1)) (volume.prod μ) := by
  have hi : Integrable (window a b) := by
    exact (integrableOn_const (measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  have hm : Measurable (window a b) := measurable_const.indicator measurableSet_Ico
  refine (integrable_prod_iff' (hm.comp (measurable_snd.sub measurable_fst)
    |>.aestronglyMeasurable)).mpr ⟨Eventually.of_forall fun y => hi.comp_sub_left y, ?_⟩
  change Integrable (fun y : ℝ => ∫ x : ℝ, ‖window a b (y - x)‖) μ
  simp_rw [integral_sub_left_eq_self (fun x => ‖window a b x‖) volume]
  exact integrable_const _

private theorem window_mass {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    (∫ y, window a b (y - z) ∂μ) =
      ((μ.real (Iio (b + z)) - μ.real (Iio (a + z)) : ℝ) : ℂ) := by
  have he : (fun y => window a b (y - z)) =
      (Iio (b + z) \ Iio (a + z)).indicator (fun _ => (1 : ℂ)) := by
    funext y
    simp [window, indicator, le_sub_iff_add_le, sub_lt_iff_lt_add]
  rw [he, integral_indicator (measurableSet_Iio.diff measurableSet_Iio),
    setIntegral_const, measureReal_sdiff (Iio_subset_Iio (add_le_add_left hab z))
      measurableSet_Iio, Complex.real_smul, mul_one]

private theorem window_fourier (a b w : ℝ) :
    𝓕 (fun z => ∫ y, window a b (y - z) ∂μ) w =
      ∫ x in Ico a b, wave w x * spectrum μ w := by
  let e := fun z : ℝ => Complex.exp ((-freq w : ℝ) * (z : ℂ) * I)
  have he (z : ℝ) : ‖e z‖ = 1 := by simp [e, Complex.norm_exp]
  have hexp (z : ℝ) : Complex.exp (↑(-2 * π * inner ℝ z w) * I) = e z := by
    simp [e, freq, mul_assoc]
  have hi : Integrable (Function.uncurry (fun z y => e z * window a b (y-z)))
      (volume.prod μ) := by
    have hw := window_integrable (μ := μ) a b
    have hm : Continuous (fun z : ℝ × ℝ => e z.1) := by unfold e; fun_prop
    refine hw.mono (hm.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by simp [Function.uncurry, he]
  have hinner (y : ℝ) : (∫ z : ℝ, e z * window a b (y-z)) =
      (∫ x in Ico a b, wave w x) * e y := by
    rw [← integral_sub_left_eq_self _ volume y, ← integral_mul_const,
      ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [sub_sub_cancel]
    by_cases hx : x ∈ Ico a b
    · simp only [window, indicator_of_mem hx, mul_one, wave, e, ← Complex.exp_add,
        Complex.ofReal_neg, Complex.ofReal_sub]
      congr 1
      ring
    · simp [window, hx]
  rw [Real.fourier_eq']
  simp_rw [hexp, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap hi]
  simp_rw [hinner]
  rw [integral_const_mul, integral_mul_const, spectrum, charFun_apply_real]

theorem inverse_interval (hc : Continuous (fun x => μ.real (Iio x)))
    (hi : Integrable (spectrum μ)) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Ico a b, ∫ w, wave w x * spectrum μ w) =
      ((μ.real (Iio b) - μ.real (Iio a) : ℝ) : ℂ) := by
  let H := fun z : ℝ => ∫ y, window a b (y - z) ∂μ
  have hH : Integrable H := (window_integrable a b).integral_prod_left
  have hcont : Continuous H := by
    simp_rw [H, window_mass hab]
    exact Complex.continuous_ofReal.comp ((hc.comp (continuous_const.add continuous_id)).sub
      (hc.comp (continuous_const.add continuous_id)))
  have hj : Integrable (Function.uncurry (fun x w => wave w x * spectrum μ w))
      ((volume.restrict (Ico a b)).prod volume) := by
    have hw : Continuous (fun z : ℝ × ℝ => wave z.2 z.1) := by unfold wave freq; fun_prop
    refine (hi.comp_snd (μ := volume.restrict (Ico a b))).mono
      (hw.aestronglyMeasurable.mul (spectrum_continuous.comp continuous_snd).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by simp [Function.uncurry]
  have hF : 𝓕 H = fun w => ∫ x in Ico a b, wave w x * spectrum μ w :=
    funext (window_fourier a b)
  have hFi : Integrable (𝓕 H) := by rw [hF]; exact hj.integral_prod_right
  have hv := hH.fourierInv_fourier_eq hFi (hcont.continuousAt (x := 0))
  rw [Real.fourierInv_eq', hF] at hv
  rw [integral_integral_swap hj]
  simpa [H, window_mass hab] using hv

end LargeSieve.Density
