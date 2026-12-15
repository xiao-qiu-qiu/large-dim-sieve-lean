import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-! The size-bias identity gives a scalar ODE for the Fourier energy. -/

open MeasureTheory Set Real
open Complex (I)
open scoped ENNReal ComplexConjugate

namespace LargeSieve.Density

variable {κ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem uniform_char {t : ℝ} (ht : 0 < t) :
    charFun (volume.restrict (Ioc (0 : ℝ) 1)) t =
      (Complex.exp (t * I) - 1) / (t * I) := by
  rw [charFun_apply_real, ← intervalIntegral.integral_of_le zero_le_one]
  have h : (t : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') Complex.I_ne_zero
  simp_rw [mul_right_comm (t : ℂ) _ I]
  rw [integral_exp_mul_complex h]
  simp

private theorem char_deriv (hk : 0 ≤ κ) (hs : ∀ᵐ x ∂μ, 0 ≤ x)
    (hi : Integrable id μ) (hc : μ.withDensity ENNReal.ofReal =
      ENNReal.ofReal κ • (μ.conv (volume.restrict (Ioc 0 1))))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (charFun μ)
      ((κ : ℂ) * (Complex.exp (t * I) - 1) / t * charFun μ t) t := by
  have hm : MemLp id ((1 : ℕ) : ℝ≥0∞) μ := by
    simpa only [Nat.cast_one, memLp_one_iff_integrable] using hi
  have hd := ((contDiff_charFun hm).differentiable (by simp) t).hasDerivAt
  have he := iteratedDeriv_charFun (t := t) hm
  rw [iteratedDeriv_one, pow_one] at he
  have hw : (∫ x : ℝ, (x : ℂ)^1 * Complex.exp (t * x * I) ∂μ) =
      charFun (μ.withDensity ENNReal.ofReal) t := by
    rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [pow_one, ENNReal.toReal_ofReal hx, Complex.real_smul]
  rw [hw, hc, charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal hk,
    Complex.real_smul, ← charFun_apply, charFun_conv, uniform_char ht] at he
  rw [he] at hd
  convert hd using 1
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hi' := Complex.I_ne_zero
  field_simp

theorem energy_deriv (hk : 0 ≤ κ) (hs : ∀ᵐ x ∂μ, 0 ≤ x)
    (hi : Integrable id μ) (hc : μ.withDensity ENNReal.ofReal =
      ENNReal.ofReal κ • (μ.conv (volume.restrict (Ioc 0 1))))
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ‖charFun μ s‖^2)
      (-(2 * κ * (1 - cos t) * ‖charFun μ t‖^2) / t) t := by
  have hd := (char_deriv hk hs hi hc ht).norm_sq
  rw [Complex.inner, mul_assoc _ (charFun μ t), Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at hd
  convert hd using 1
  rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re,
    Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  ring

end LargeSieve.Density
