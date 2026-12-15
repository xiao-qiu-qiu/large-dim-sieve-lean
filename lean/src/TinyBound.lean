import TinyGrid

/-! A conditional square bound that can be averaged on a finite mesh. -/
namespace LargeSieve.Tiny
open Finset
noncomputable section

variable {P : Factors} {g t : ℕ → ℝ} {u : ℝ}

private lemma pointwise (hu : 0 < u ∧ u ≤ 1) (y x c : ℝ) :
    2 * c * (u * (if x < y + (1-u)/2 then 1 else 0) - (L (y-x) - L (y-u-x))) -
      c ^ 2 * (if x < y + (1-u)/2 then 1 else 0) ≤ u + jump u (y-x) := by
  by_cases hx : x < y + (1-u)/2
  · rw [ite_eq_left hx, mul_one, mul_one]
    refine le_trans (show _ ≤ (u - (L (y-x) - L (y-u-x))) ^ 2 from
      by linarith only [sq_nonneg (c - (u - (L (y-x) - L (y-u-x))))]) ?_
    by_cases hj : 0 < y-x ∧ y-x ≤ u
    · rw [jump, ite_eq_left hj, L, L, ite_eq_left hj.1,
        ite_eq_right (by linarith [hj.2] : ¬0 < y-u-x)]
      have hsq : (u - (y-x+1/2 - 0)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
        rw [sq_le_sq, abs_one, abs_le]
        constructor <;> linarith [hj.1, hj.2, hu.2]
      linarith only [hsq, hu.1]
    · rw [jump, ite_eq_right hj]
      by_cases hy : 0 < y-x
      · have h : 0 < y-u-x := by linarith [lt_of_not_ge (fun h => hj ⟨hy, h⟩)]
        rw [L, L, ite_eq_left hy, ite_eq_left h]
        linarith only [hu.1]
      · rw [L, L, ite_eq_right hy, ite_eq_right (by linarith [hu.1] : ¬0 < y-u-x)]
        nlinarith [hu.1, hu.2]
  · have hy : ¬0 < y-x := by linarith [hu.2]
    rw [ite_eq_right hx, L, L, ite_eq_right hy,
      ite_eq_right (by linarith [hu.1] : ¬0 < y-u-x), jump,
      ite_eq_right (fun h => hy h.1)]
    linarith only [hu.1]

/-- Conditional Cauchy by testing `2 c m - c² F` at `c = m / F`. -/
lemma conditional (hg : Good P g) (hu : 0 < u ∧ u ≤ 1) (t : ℕ → ℝ) (y : ℝ) :
    (u * cdf P g t (y + (1-u)/2) - diffMean P g t u y) ^ 2 /
        cdf P g t (y + (1-u)/2) ≤
      mean P g t (fun x => u + jump u (y-x)) := by
  let F := cdf P g t (y + (1-u)/2)
  let m := u * F - diffMean P g t u y
  have ev (c : ℝ) : 2 * c * m - c ^ 2 * F ≤ mean P g t (fun x => u + jump u (y-x)) := by
    unfold m F cdf diffMean
    rw [← Moment.scale, ← Moment.sub, ← Moment.scale, ← Moment.scale, ← Moment.sub]
    exact Moment.mono hg fun x => pointwise hu y x c
  have eq : m ^ 2 / F = 2 * (m / F) * m - (m / F) ^ 2 * F := by
    by_cases h : F = 0
    · simp [h]
    field_simp
    ring
  exact eq.trans_le (ev _)

lemma average_mean {n : ℕ} {d C : ℝ} (hg : Good P g) (t : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ) (h : ∀ x, d * (∑ i ∈ range n, f i x) ≤ C) :
    d * (∑ i ∈ range n, mean P g t (f i)) ≤ C := by
  refine le_trans (le_of_eq ?_) (Moment.bound (t := t) hg h)
  unfold mean
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun D _ => by rw [← mul_sum, mul_left_comm]

end
end LargeSieve.Tiny
