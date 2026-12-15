import DensDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Taylor's bound for the distribution function, valid in both directions. -/

namespace LargeSieve.Ratio
open MeasureTheory Real

private lemma step {f g : ℝ → ℝ} {x B : ℝ} {n : ℕ} (hB : 0 ≤ B)
    (h0 : f x = 0) (hd : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, |g y| ≤ B * |y - x| ^ n) (z : ℝ) :
    |f z| ≤ B * |z - x| ^ (n + 1) := by
  let S := Metric.closedBall x |z - x|
  have hx : x ∈ S := Metric.mem_closedBall_self (abs_nonneg _)
  have hz : z ∈ S := Metric.mem_closedBall.mpr (Real.dist_eq _ _).le
  have hbound (y : ℝ) (hy : y ∈ S) : ‖g y‖ ≤ B * |z - x| ^ n := by
    rw [norm_eq_abs]
    apply (hg y).trans
    have hy' := Metric.mem_closedBall.mp hy
    rw [Real.dist_eq] at hy'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy' n) hB
  have h := (convex_closedBall x |z - x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) hbound hx hz
  simpa only [h0, sub_zero, norm_eq_abs, pow_succ, mul_assoc] using h

variable {K κ : ℝ} {μ : Measure ℝ}

theorem cdf_taylor (d : Dens K κ μ) (x h : ℝ) :
    |μ.real (Set.Iio (x + h)) - μ.real (Set.Iio x) -
      d.p x * h - d.p1 x / 2 * h ^ 2 - d.p2 x / 6 * h ^ 3 - d.p3 x / 24 * h ^ 4| ≤
      K / (√κ) ^ 5 * |h| ^ 5 := by
  let B := K / (√κ) ^ 5
  have hB : 0 ≤ B := (abs_nonneg _).trans (d.bound4 x)
  let e4 := fun y => d.p3 y - d.p3 x
  let e3 := fun y => d.p2 y - d.p2 x - d.p3 x * (y - x)
  let e2 := fun y => d.p1 y - d.p1 x - d.p2 x * (y - x) - d.p3 x / 2 * (y - x) ^ 2
  let e1 := fun y => d.p y - d.p x - d.p1 x * (y - x) - d.p2 x / 2 * (y - x) ^ 2 -
    d.p3 x / 6 * (y - x) ^ 3
  let e0 := fun y => μ.real (Set.Iio y) - μ.real (Set.Iio x) - d.p x * (y - x) -
    d.p1 x / 2 * (y - x) ^ 2 - d.p2 x / 6 * (y - x) ^ 3 - d.p3 x / 24 * (y - x) ^ 4
  have ht (y : ℝ) := (hasDerivAt_id' y).sub_const x
  have h4 : ∀ y, |e4 y| ≤ B * |y - x| ^ 1 :=
    step (n := 0) hB (sub_self _) (fun y => (d.deriv3 y).sub_const _)
      (fun y => by simpa only [pow_zero, mul_one] using d.bound4 y)
  have h3 : ∀ y, |e3 y| ≤ B * |y - x| ^ 2 := by
    refine step hB (by simp [e3]) (fun y => ?_) h4
    unfold e4
    convert ((d.deriv2 y).sub_const (d.p2 x)).sub ((ht y).const_mul (d.p3 x)) using 1
    ring
  have h2 : ∀ y, |e2 y| ≤ B * |y - x| ^ 3 := by
    refine step hB (by simp [e2]) (fun y => ?_) h3
    unfold e3
    convert (((d.deriv1 y).sub_const (d.p1 x)).sub ((ht y).const_mul (d.p2 x))).sub
      (((ht y).pow 2).const_mul (d.p3 x / 2)) using 1
    ring
  have h1 : ∀ y, |e1 y| ≤ B * |y - x| ^ 4 := by
    refine step hB (by simp [e1]) (fun y => ?_) h2
    unfold e2
    convert ((((d.deriv y).sub_const (d.p x)).sub ((ht y).const_mul (d.p1 x))).sub
      (((ht y).pow 2).const_mul (d.p2 x / 2))).sub
      (((ht y).pow 3).const_mul (d.p3 x / 6)) using 1
    ring
  have h0 : ∀ y, |e0 y| ≤ B * |y - x| ^ 5 := by
    refine step hB (by simp [e0]) (fun y => ?_) h1
    unfold e1
    convert (((((d.cdf_deriv y).sub_const (μ.real (Set.Iio x))).sub
      ((ht y).const_mul (d.p x))).sub (((ht y).pow 2).const_mul (d.p1 x / 2))).sub
      (((ht y).pow 3).const_mul (d.p2 x / 6))).sub
      (((ht y).pow 4).const_mul (d.p3 x / 24)) using 1
    ring
  simpa only [e0, add_sub_cancel_left] using h0 (x + h)

end LargeSieve.Ratio
