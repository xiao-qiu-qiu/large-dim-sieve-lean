import Moment

/-! Finite summation by parts. Both applications use the same erased distribution. -/
namespace LargeSieve.Moment
open Finset
noncomputable section

variable {P : Factors} {g t : ℕ → ℝ} {p : ℕ}

private lemma marked (hg : Good P g) (hp : p ∈ P) (t : ℕ → ℝ) (f : ℝ → ℝ) :
    (∑ d ∈ P.powerset, V P g * density (odds g) d *
      ((if p ∈ d then t p else 0) * f (size t d))) =
    g p * (t p * mean (P.erase p) g t (fun x => f (t p + x))) := by
  have hh := split_sum (notMem_erase p P) (hg p hp).2
    (fun d => (if p ∈ d then t p else 0) * f (size t d))
  rw [insert_erase hp] at hh
  rw [hh, sum_eq_zero (s := (P.erase p).powerset), mul_zero, zero_add, mean, mul_sum _ _ (t p)]
  · refine congrArg (g p * ·) (sum_congr rfl fun d hd => ?_)
    have hn : p ∉ d := fun h => notMem_erase p P (mem_powerset.mp hd h)
    rw [ite_eq_left (mem_insert_self _ _), size, sum_insert hn]
    exact mul_left_comm _ _ _
  · intro d hd
    have hn : p ∉ d := fun h => notMem_erase p P (mem_powerset.mp hd h)
    simp only [ite_eq_right hn, zero_mul, mul_zero]

lemma size_bias (hg : Good P g) (t : ℕ → ℝ) (f : ℝ → ℝ) :
    mean P g t (fun x => x * f x) = ∑ p ∈ P, g p * t p *
      mean (P.erase p) g t (fun x => f (t p + x)) := by
  calc
    _ = ∑ d ∈ P.powerset, ∑ p ∈ P, V P g * density (odds g) d *
        ((if p ∈ d then t p else 0) * f (size t d)) := by
      refine sum_congr rfl fun d hd => ?_
      have he : P.filter (· ∈ d) = d := by
        ext i
        exact mem_filter.trans ⟨And.right, fun h => ⟨mem_powerset.mp hd h, h⟩⟩
      rw [← mul_sum, ← sum_mul, ← sum_filter, he]
      rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => (marked hg hi t f).trans (mul_assoc _ _ _).symm

lemma first (hg : Good P g) (t : ℕ → ℝ) : mean P g t id = center P g t := by
  have h := size_bias hg t (fun _ => 1)
  simp only [mul_one] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  rw [const (restrict hg (erase_subset i P)), mul_one]

theorem covariance (hg : Good P g) (t : ℕ → ℝ) (f : ℝ → ℝ) :
    mean P g t (fun x => (center P g t - x) * f x) =
      ∑ p ∈ P, varWeight g p * t p *
        mean (P.erase p) g t (fun x => f x - f (t p + x)) := by
  simp only [sub_mul, sub, scale, size_bias hg]
  unfold center
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [erase_mean hg hi, varWeight]
  ring

lemma variance (hg : Good P g) (t : ℕ → ℝ) :
    mean P g t (fun x => (center P g t - x)^2) =
      ∑ p ∈ P, varWeight g p * t p ^ 2 := by
  simp only [sq]
  rw [covariance hg t (fun x => center P g t - x)]
  refine sum_congr rfl fun i _ => ?_
  rw [show (fun x => center P g t - x - (center P g t - (t i + x))) =
    fun _ : ℝ => t i by funext; ring, const (restrict hg (erase_subset i P)), mul_assoc]

lemma variance_le (hg : Good P g) (ht : ∀ i ∈ P, 0 < t i ∧ t i < 1) :
    mean P g t (fun x => (center P g t - x)^2) ≤ center P g t := by
  rw [variance hg]
  refine sum_le_sum fun i hi => mul_le_mul (var_le hg hi) ?_ (sq_nonneg _) (hg i hi).1
  exact pow_le_of_le_one (ht i hi).1.le (ht i hi).2.le (by decide)

end
end LargeSieve.Moment
