import DensChar
import DensDecay
import DensInversion
import Law
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrable majorants for all the Fourier multipliers used in the density. -/

open MeasureTheory Real Filter

namespace LargeSieve.Density

variable {κ : ℝ} {μ : Measure ℝ}

private theorem char_bound (h : Law κ μ) (hk : 12 ≤ κ) (u : ℝ) :
    (1 + (√κ * u)^2)^3 * ‖charFun μ u‖ ≤ 256^3 := by
  let _ := h.prob
  have hk0 : 0 ≤ κ := by linarith
  have hi : Integrable id μ := by
    change Integrable (fun x : ℝ => x) μ
    simpa using (laplace_derivative h.integrable h.transform 0).1
  have ht := energy_bound (E := fun t => ‖charFun μ t‖^2) hk
    (continuous_charFun.norm.pow 2) (fun _ => sq_nonneg _) (by simp)
    (energy_deriv hk0 h.support hi h.convolution) (abs_nonneg u)
  have he : ‖charFun μ |u|‖ = ‖charFun μ u‖ := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · simp [abs_of_nonpos hu]
  rw [sq_abs, he] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (√κ) u, sq_sqrt hk0]
  calc
    _ = 4^6 * (((1 + κ * u^2) / 4)^6 * ‖charFun μ u‖^2) := by ring
    _ ≤ 4^6 * (64 : ℝ)^6 := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = _ := by norm_num

private theorem pow_bound (x : ℝ) {j : ℕ} (hj : j ≤ 4) :
    |x|^j ≤ (1 + x^2)^2 := by
  rcases le_total |x| 1 with hx | hx
  · exact (pow_le_one₀ (abs_nonneg _) hx).trans (one_le_pow₀ (by nlinarith))
  calc
    _ ≤ |x|^4 := pow_le_pow_right₀ hx hj
    _ = (x^2)^2 := by rw [← pow_mul, show 2 * 2 = 4 by rfl, ← abs_pow,
        abs_of_nonneg (by positivity)]
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2

noncomputable def moment (μ : Measure ℝ) (j : ℕ) (w : ℝ) : ℝ :=
  |freq w|^j * ‖spectrum μ w‖

theorem moment_bound (h : Law κ μ) (hk : 12 ≤ κ) {j : ℕ} (hj : j ≤ 4) :
    Integrable (moment μ j) ∧ (∫ w, moment μ j w) ≤ 256^3 / (√κ)^(j+1) := by
  let _ := h.prob
  have hk0 : 0 < κ := by linarith
  have hs := sqrt_pos.mpr hk0
  let b := √κ * (2 * π)
  have hb : 0 < b := by unfold b; positivity
  let g := fun w : ℝ => (256^3 / (√κ)^j) * (1 + (b * w)^2)⁻¹
  have hi : Integrable g := (integrable_inv_one_add_mul_sq hb.ne').const_mul _
  have hp (w : ℝ) : moment μ j w ≤ g w := by
    have hh := char_bound h hk (-freq w)
    rw [mul_neg, neg_sq] at hh
    have hw : b * w = √κ * freq w := by unfold b freq; ring
    unfold moment spectrum g
    rw [hw, ← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    calc
      _ = |√κ * freq w|^j * (1 + (√κ * freq w)^2) * ‖charFun μ (-freq w)‖ := by
        rw [abs_mul, abs_of_pos hs, mul_pow]
        ring
      _ ≤ (1 + (√κ * freq w)^2)^2 * (1 + (√κ * freq w)^2) *
          ‖charFun μ (-freq w)‖ := by
        gcongr
        exact pow_bound _ hj
      _ ≤ _ := by rw [← pow_succ]; exact hh
  have hm : Integrable (moment μ j) := by
    have hm' : Continuous (moment μ j) := by
      exact (((show Continuous freq by unfold freq; fun_prop).abs.pow j).mul
        spectrum_continuous.norm)
    refine hi.mono' hm'.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ moment μ j w by unfold moment; positivity)]
    exact hp w
  refine ⟨hm, (integral_mono hm hi hp).trans ?_⟩
  unfold g
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos hb, pow_succ (√κ) j]
  unfold b
  field_simp
  norm_num

end LargeSieve.Density
