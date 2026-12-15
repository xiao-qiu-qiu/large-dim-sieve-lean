import DensDefs
import Law
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace LargeSieve.Gain
open MeasureTheory Real

variable {κ K r : ℝ} {μ : Measure ℝ}

lemma cdf_lipschitz (d : Dens K κ μ) (x y : ℝ) :
    |μ.real (Set.Iio y) - μ.real (Set.Iio x)| ≤ K / √κ * |y - x| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (d.cdf_deriv z).hasDerivWithinAt)
    (fun z _ => by rw [norm_eq_abs]; exact d.bound z) (Set.mem_univ x) (Set.mem_univ y)
  simpa only [norm_eq_abs] using h

private lemma local_step {f f' : ℝ → ℝ} {x E : ℝ} (hf : f x = 0)
    (hd : ∀ y, HasDerivAt f (f' y) y)
    (he : ∀ y, |y - x| ≤ 1 → |f' y| ≤ E) (z : ℝ) (hz : |z - x| ≤ 1) :
    |f z| ≤ E := by
  have hx : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
  have hz' : z ∈ Metric.closedBall x 1 := Metric.mem_closedBall.mpr (by rwa [Real.dist_eq])
  have hb (y : ℝ) (hy : y ∈ Metric.closedBall x 1) : ‖f' y‖ ≤ E := by
    rw [norm_eq_abs]
    exact he y (by simpa only [Metric.mem_closedBall, Real.dist_eq] using hy)
  have h := (convex_closedBall x 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) hb hx hz'
  rw [hf, sub_zero, norm_eq_abs, norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hb x hx)) hz)

private lemma quadratic (d : Dens K κ μ) (r v : ℝ) (hv : |v| ≤ 1) :
    |μ.real (Set.Iio (r + v)) - μ.real (Set.Iio r) - d.p r * v - d.p1 r / 2 * v ^ 2| ≤
      K / (√κ)^3 := by
  let e₂ := fun y => d.p1 y - d.p1 r
  let e₁ := fun y => d.p y - d.p r - d.p1 r * (y - r)
  let e₀ := fun y => μ.real (Set.Iio y) - μ.real (Set.Iio r) - d.p r * (y - r) -
    d.p1 r / 2 * (y - r) ^ 2
  have ht (y : ℝ) := (hasDerivAt_id' y).sub_const r
  have h₂ : ∀ y, |y - r| ≤ 1 → |e₂ y| ≤ K / (√κ)^3 :=
    local_step (sub_self _) (fun y => (d.deriv1 y).sub_const _) (fun y _ => d.bound2 y)
  have h₁ : ∀ y, |y - r| ≤ 1 → |e₁ y| ≤ K / (√κ)^3 := by
    refine local_step (by simp [e₁]) (fun y => ?_) h₂
    unfold e₂
    convert ((d.deriv y).sub_const (d.p r)).sub ((ht y).const_mul (d.p1 r)) using 1
    ring
  have h₀ : ∀ y, |y - r| ≤ 1 → |e₀ y| ≤ K / (√κ)^3 := by
    refine local_step (by simp [e₀]) (fun y => ?_) h₁
    unfold e₁
    convert (((d.cdf_deriv y).sub_const (μ.real (Set.Iio r))).sub
      ((ht y).const_mul (d.p r))).sub (((ht y).pow 2).const_mul (d.p1 r / 2)) using 1
    ring
  simpa only [e₀, add_sub_cancel_left] using h₀ (r + v) (by simpa using hv)

/-- The delay equation identifies the derivative at the right endpoint
with the average over the preceding unit interval, up to the factor `κ/r`. -/
theorem slope (law : Law κ μ) (d : Dens K κ μ) (hk : 4 ≤ κ) (hr : |r - κ| ≤ 1) :
    |d.p1 r| ≤ 4 * (K / (√κ)^3) := by
  have hk' : 0 < κ := by linarith
  have hr' : 0 < r := by linarith [(abs_le.mp hr).1]
  have h := (d.cdf_deriv r).unique (law.cdf_deriv (by linarith) r hr')
  rw [eq_div_iff hr'.ne'] at h
  have he : |μ.real (Set.Iio r) - μ.real (Set.Iio (r - 1)) - d.p r| ≤ K / (√κ)^3 := by
    apply le_of_mul_le_mul_left _ hk'
    have hmul (a : ℝ) : κ * |a| = |κ * a| := by rw [abs_mul, abs_of_pos hk']
    rw [hmul,
      show κ * (μ.real (Set.Iio r) - μ.real (Set.Iio (r - 1)) - d.p r) =
        (r - κ) * d.p r by rw [mul_sub, ← h]; ring, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hr).trans ((d.bound r).trans_eq ?_)
    rw [show (√κ)^3 = √κ * κ by rw [pow_succ, sq_sqrt hk'.le, mul_comm]]
    have hs := sqrt_pos_of_pos hk'
    field_simp
  have hq := quadratic d r (-1) (by norm_num)
  rw [← sub_eq_add_neg, abs_le] at hq
  rw [abs_le] at he ⊢
  constructor <;> linarith only [hq.1, hq.2, he.1, he.2]

theorem affine (law : Law κ μ) (d : Dens K κ μ) (hk : 4 ≤ κ) (hr : |r - κ| ≤ 1)
    (v : ℝ) (hv : |v| ≤ 1) :
    |μ.real (Set.Iio (r + v)) - (μ.real (Set.Iio r) + d.p r * v)| ≤ 3 * (K / (√κ)^3) := by
  have hv₂ : v ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have h : |d.p1 r / 2 * v ^ 2| ≤ 4 * (K / (√κ)^3) / 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    refine (mul_le_of_le_one_right (abs_nonneg _) hv₂).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (slope law d hk hr) zero_le_two
  have hq := quadratic d r v hv
  rw [abs_le] at h hq ⊢
  constructor <;> linarith only [h.1, h.2, hq.1, hq.2]

end LargeSieve.Gain
