import Reduction
import Prefix
import Jump

namespace LargeSieve.Gain
open Finset
noncomputable section

variable {P : Factors} {g t : ℕ → ℝ} {κ ε r R : ℝ}

def below (r x : ℝ) : ℝ := if x < r then 1 else 0

def leftMoment (P : Factors) (g t : ℕ → ℝ) (r : ℝ) :=
  mean P g t (fun x => (center P g t - x) * below r x)

private lemma split_trunc (M r x : ℝ) :
    trunc M r x = L (r - x) - (r + 1/2 - M) * below r x := by
  unfold trunc L below
  simp only [sub_pos]
  split <;> ring

private lemma split_mean (P : Factors) (g t : ℕ → ℝ) (M r u : ℝ) :
    mean P g t (gain M r u) = Moment.discrepancy P g t u r +
      (r + 1/2 - M) * mean P g t (fun x => below r x - below r (u + x)) := by
  unfold Moment.discrepancy cdf diffMean
  rw [← Moment.scale, ← Moment.sub, ← Moment.scale, ← Moment.add]
  refine congrArg (mean P g t) (funext fun x => ?_)
  rw [gain, split_trunc, split_trunc, show r - (u + x) = r - u - x by ring]
  ring

/-- Summing the step-function part first gives an exact covariance. -/
theorem identity (hg : Good P g) (t : ℕ → ℝ) (r : ℝ) :
    (∑ p ∈ P, varWeight g p * t p *
      mean (P.erase p) g t (gain (center P g t) r (t p))) =
    (∑ p ∈ P, varWeight g p * t p * Moment.discrepancy (P.erase p) g t (t p) r) +
      (r + 1/2 - center P g t) * leftMoment P g t r := by
  rw [leftMoment, Moment.covariance hg t (below r), mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by rw [split_mean]; ring

private lemma outside {M : ℝ} (hR : 16 ≤ R) (hr : |r - M| ≤ 2) (x : ℝ) :
    R * (1 - (below (M + R) x - below (M - R) x)) ≤
      2 * ((M - x) * below r x) - (M - x) + 4 := by
  rw [abs_le] at hr
  unfold below
  split_ifs <;> linarith

/-- At least half the mass lies outside the central window. Centering
then converts absolute deviation to a one-sided first moment. -/
theorem left_lower (hg : Good P g) (hR : 16 ≤ R) (hr : |r - center P g t| ≤ 2)
    (hwindow : cdf P g t (center P g t + R) - cdf P g t (center P g t - R) ≤ 1/2) :
    R / 8 ≤ leftMoment P g t r := by
  let M := center P g t
  have hzero : mean P g t (fun x => M - x) = 0 := by
    change mean P g t (fun x => M - id x) = 0
    rw [Moment.sub P g t (fun _ => M) id, Moment.const hg, Moment.first hg]
    exact sub_self _
  have hl : mean P g t (fun x => R * (1 - (below (M + R) x - below (M - R) x))) =
      R * (1 - (cdf P g t (M + R) - cdf P g t (M - R))) := by
    rw [Moment.scale, Moment.sub, Moment.const hg, Moment.sub]
    rfl
  have hu : mean P g t (fun x => 2 * ((M - x) * below r x) - (M - x) + 4) =
      2 * leftMoment P g t r + 4 := by
    rw [Moment.add, Moment.const hg, Moment.sub, Moment.scale, hzero, sub_zero]
    rfl
  have h := Moment.mono (t := t) hg (outside hR hr)
  rw [hl, hu] at h
  have hh : 1/2 ≤ 1 - (cdf P g t (M + R) - cdf P g t (M - R)) := by
    unfold M
    linarith
  linarith [(mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ R)).trans h]

theorem error_lower (h : Regular κ ε P g t) (hM : center P g t ≤ 2 * κ)
    {E : ℝ} (hE : 0 ≤ E)
    (herr : ∀ p ∈ P, |Moment.discrepancy (P.erase p) g t (t p) r| ≤ E) :
    -(2 * κ * E) ≤ ∑ p ∈ P, varWeight g p * t p * Moment.discrepancy (P.erase p) g t (t p) r := by
  have hsum : ∑ p ∈ P, varWeight g p * t p ≤ 2 * κ :=
    (sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (Moment.var_le h.good hp) (h.cost p hp).1.le).trans hM
  refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hsum hE)) ?_
  rw [sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (abs_le.mp (herr p hp)).1
    (mul_nonneg (Moment.var_nonneg h.good hp) (h.cost p hp).1.le)

end
end LargeSieve.Gain
