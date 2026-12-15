import RatioInterp
import RatioTail

/-! §4. Exponential bounds for the squared density and derivative relative to the CDF. -/

namespace LargeSieve
open MeasureTheory Real Set

namespace Ratio

private lemma square_bound {a r t F B v : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hF : t ^ 5 ≤ F) (hv : t ≤ exp (1 / 5) * exp (-v / 5))
    (ha : |a| * r ≤ B * t ^ 3) :
    a ^ 2 ≤ (B ^ 2 * exp (1 / 5) / r ^ 2) * exp (-v / 5) * F := by
  have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hr.le) ha 2
  rw [mul_pow, sq_abs] at hsq
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  calc
    _ ≤ (B * t ^ 3) ^ 2 := hsq
    _ = B ^ 2 * (t ^ 5 * t) := by ring
    _ ≤ B ^ 2 * (F * (exp (1 / 5) * exp (-v / 5))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hF hv ht (le_trans (by positivity) hF)) (sq_nonneg _)
    _ = _ := by field_simp

end Ratio

open Ratio

/-- The same constant works for both estimates and all laws and translates. -/
theorem density_ratios (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (κ : ℝ), 1 ≤ κ → ∀ μ : Measure ℝ, Law κ μ →
      ∀ d : Dens K κ μ, ∀ x : ℝ,
        (d.p x)^2 ≤ (C/κ) * Real.exp (-|(x-κ)/Real.sqrt κ|/5) * μ.real (Set.Iio x) ∧
        (d.p1 x)^2 ≤ (C/κ^2) * Real.exp (-|(x-κ)/Real.sqrt κ|/5) * μ.real (Set.Iio x) := by
  have hB : 1 ≤ coeffBound K := by unfold coeffBound; linarith
  refine ⟨(coeffBound K) ^ 2 * exp (1 / 5),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_exp (by norm_num)), ?_⟩
  intro κ hk μ h d x
  let _ := h.prob
  let F := μ.real (Iio x)
  let q := min F (1 - F)
  let t := q ^ (1 / 5 : ℝ)
  have hk0 := zero_lt_one.trans_le hk
  have hr := sqrt_pos.mpr hk0
  have hq0 : 0 ≤ q := le_min measureReal_nonneg (sub_nonneg.mpr (cdf_le_one μ x))
  have hqF : q ≤ F := min_le_left _ _
  have ht : 0 ≤ t := rpow_nonneg hq0 _
  have ht1 : t ≤ 1 := rpow_le_one hq0 (hqF.trans (cdf_le_one μ x)) (by norm_num)
  have ht5 : t ^ 5 = q := by
    unfold t
    rw [← rpow_mul_natCast hq0]
    norm_num
  have hv : t ≤ exp (1 / 5) * exp (-|(x - κ) / √κ| / 5) := by
    refine (rpow_le_rpow hq0 (min_tail h hk x) (by norm_num : (0 : ℝ) ≤ 1 / 5)).trans ?_
    rw [← exp_mul, ← exp_add]
    exact le_of_eq (by congr 1; ring)
  obtain ⟨hp, hp1⟩ := interpolate hK hk d x t ht ht5.ge
  have hp' := hp.trans (mul_le_mul_of_nonneg_left
    (show t ^ 4 ≤ t ^ 3 by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) ht1)
    (zero_le_one.trans hB))
  have hF := ht5.le.trans hqF
  have ha := square_bound hr ht hF hv hp'
  have hb := square_bound (sq_pos_of_pos hr) ht hF hv hp1
  rw [sq_sqrt hk0.le] at ha hb
  exact ⟨ha, hb⟩

end LargeSieve
