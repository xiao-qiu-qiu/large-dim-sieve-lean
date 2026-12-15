import LawExists
import LawDerivative
import LawDensity

namespace LargeSieve
open Real MeasureTheory Filter Set
open scoped Topology ENNReal

variable {κ : ℝ} {μ : Measure ℝ}

theorem Law.zero_mass (h : Law κ μ) (hk : 1 ≤ κ) : μ {0} = 0 := by
  let _ := h.prob
  have ht : Tendsto (fun t : ℝ => (t+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun x : ℝ => show x ≤ x + 1 from le_add_of_nonneg_right zero_le_one) tendsto_id)
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hi := setIntegral_le_integral (μ := μ) (s := ({0} : Set ℝ)) (h.integrable t)
    (Eventually.of_forall fun x => (exp_pos _).le)
  rw [h.transform] at hi
  simpa [measureReal_def] using hi.trans (laplace_bound hk ht)

theorem Law.convolution (h : Law κ μ) :
    μ.withDensity ENNReal.ofReal = ENNReal.ofReal κ • (μ.conv (volume.restrict (Ioc 0 1))) := by
  let _ := h.prob
  exact laplace_convolution h.support h.integrable h.transform

theorem Law.diffuse (h : Law κ μ) (hk : 1 ≤ κ) : NullSingletonClass μ := by
  let _ := h.prob
  exact law_null_singletons h.support (h.zero_mass hk) h.convolution

theorem Law.cdf_deriv (h : Law κ μ) (hk : 1 ≤ κ) (v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun x => μ.real (Iio x)) (κ * (μ.real (Iio v) - μ.real (Iio (v-1))) / v) v := by
  let _ := h.prob
  exact law_strict_cdf_deriv (zero_le_one.trans hk) h.support (h.zero_mass hk) h.convolution hv

end LargeSieve
