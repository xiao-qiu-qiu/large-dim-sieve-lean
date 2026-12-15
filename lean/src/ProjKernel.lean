import ProjSquare

/-! The earlier-label projection, including the zero-probability case. -/
namespace LargeSieve
open Finset
noncomputable section

variable {A : Factors} {g t : ℕ → ℝ} {u : ℝ}

theorem abs_diffMean_le (hg : ∀ p ∈ A, 0 ≤ g p ∧ g p < 1)
    (hu : 0 < u ∧ u ≤ 1) (y : ℝ) :
    |diffMean A g t u y| ≤ cdf A g t (y + (1 - u) / 2) * (u + 1 / 2) := by
  have bound (x : ℝ) : |L (y - x) - L (y - u - x)| ≤
      (if x < y + (1 - u) / 2 then 1 else 0) * (u + 1 / 2) := by
    rw [abs_le]
    unfold L
    split_ifs <;> constructor <;> linarith [hu.1, hu.2]
  unfold diffMean cdf mean
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hw := mul_nonneg (Projection.V_pos hg).le
    (density_odds_nonneg g d fun p hp => hg p (mem_powerset.mp hd hp))
  rw [abs_mul, abs_of_nonneg hw, mul_assoc _ _ (u + 1 / 2)]
  exact mul_le_mul_of_nonneg_left (bound _) hw

namespace Projection

def kernel (A : Factors) (g t : ℕ → ℝ) (u y x : ℝ) : ℝ :=
  (if x < y + (1 - u) / 2 then 1 else 0) *
    (diffMean A g t u y / cdf A g t (y + (1 - u) / 2))

lemma kernel_bound (hg : ∀ p ∈ A, 0 ≤ g p ∧ g p < 1) (hu : 0 < u ∧ u ≤ 1)
    (y x : ℝ) : |kernel A g t u y x| ≤ u + 1 / 2 := by
  have hK : 0 ≤ u + 1 / 2 := by linarith [hu.1]
  unfold kernel
  split
  · rw [one_mul, abs_div]
    by_cases hz : cdf A g t (y + (1 - u) / 2) = 0
    · simpa [hz] using hK
    rw [div_le_iff₀ (abs_pos.mpr hz), mul_comm]
    exact (abs_diffMean_le hg hu y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hK)
  · simpa using hK

lemma kernel_mean (hg : ∀ p ∈ A, 0 ≤ g p ∧ g p < 1) (hu : 0 < u ∧ u ≤ 1)
    (t : ℕ → ℝ) (y : ℝ) :
    mean A g t (kernel A g t u y) = diffMean A g t u y := by
  have he : mean A g t (kernel A g t u y) = cdf A g t (y + (1 - u) / 2) *
      (diffMean A g t u y / cdf A g t (y + (1 - u) / 2)) := by
    rw [mean, cdf, mean, sum_mul]
    exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
  rw [he]
  by_cases hz : cdf A g t (y + (1 - u) / 2) = 0
  · have h := abs_diffMean_le (t := t) hg hu y
    rw [hz, zero_mul] at h
    rw [hz, zero_mul, abs_nonpos_iff.mp h]
  exact mul_div_cancel₀ _ hz

lemma kernel_square (A : Factors) (g t : ℕ → ℝ) (u y : ℝ) :
    mean A g t (fun x => kernel A g t u y x ^ 2) = projLoss A g t u y := by
  have he : mean A g t (fun x => kernel A g t u y x ^ 2) =
      cdf A g t (y + (1 - u) / 2) *
        (diffMean A g t u y / cdf A g t (y + (1 - u) / 2)) ^ 2 := by
    rw [mean, cdf, mean, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    unfold kernel cdf mean
    split <;> ring
  rw [he, projLoss]
  by_cases hz : cdf A g t (y + (1 - u) / 2) = 0
  · simp [hz]
  field_simp

end Projection
end
end LargeSieve
