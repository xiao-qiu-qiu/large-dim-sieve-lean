import Jump
import Reduction
import ProjKernel
import DensDefs
import Mathlib.Analysis.Calculus.MeanValue

/-! Local estimates for the first-hit defect, with a stable denominator. -/
namespace LargeSieve
open Finset Real MeasureTheory
noncomputable section

def envelope (κ x : ℝ) := exp (-|(x-κ)/√κ|/5)

structure RatioBound (C K κ : ℝ) {μ : Measure ℝ} (d : Dens K κ μ) : Prop where
  pos : 1 ≤ C
  first (x : ℝ) : d.p x ^ 2 ≤ C / κ * envelope κ x * μ.real (Set.Iio x)
  second (x : ℝ) : d.p1 x ^ 2 ≤ C / κ ^ 2 * envelope κ x * μ.real (Set.Iio x)

namespace Loss
open Moment
variable {P : Factors} {g t : ℕ → ℝ} {κ u y C η K : ℝ}

lemma linear (hg : Good P g) (t : ℕ → ℝ) (hu : 0 < u) (hu' : u ≤ 1) (y : ℝ) :
    |discrepancy P g t u y| ≤ 3 * cdf P g t (y + (1-u)/2) := by
  have hf := (cdf_bounds hg t (y + (1-u)/2)).1
  have ha := abs_le.mp (abs_diffMean_le (t := t) hg ⟨hu,hu'⟩ y)
  rw [discrepancy, abs_le]
  constructor <;> linarith only [ha.1,ha.2,hf,mul_nonneg hu.le hf,mul_le_of_le_one_left hf hu']

lemma ratio_stable {x F a E : ℝ} (hF : 0 ≤ F) (hη : 0 ≤ η) (hE : 0 ≤ E)
    (hx : |x| ≤ 3 * F) (h : |x| ≤ a + 3 * η) (ha' : a^2 ≤ E * (F+η)) :
    x^2 / F ≤ 4*E + 18*η := by
  rcases hF.eq_or_lt with h₀ | h₀
  · rw [← h₀, div_zero]
    positivity
  rw [div_le_iff₀ h₀]
  rcases le_total F η with hf | hf
  · have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hs
    linarith only [hs,mul_le_mul_of_nonneg_right hf hF,mul_nonneg hE hF,mul_nonneg hη hF]
  have hs := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at hs
  linarith only [hs,ha',sq_nonneg (a-3*η),mul_le_mul_of_nonneg_left hf hη,
    mul_le_mul_of_nonneg_left hf hE]

lemma affine_local (hg : Good P g) (hu : 0 < u) (hu' : u ≤ 1)
    {a b E : ℝ} (hE : 0 ≤ E) (hη : 0 ≤ η)
    (h : ∀ v ∈ Set.Icc (-u) ((1-u)/2),
      |cdf P g t (y+v) - (a + b*v)| ≤ E * |v| + η) :
    |discrepancy P g t u y| ≤ 3*u*E + 3*η := by
  have h₀ := h 0 ⟨by linarith, by linarith⟩
  have h₁ := h (-u) ⟨le_rfl, by linarith⟩
  have h₂ := h ((1-u)/2) ⟨by linarith, le_rfl⟩
  simp only [abs_zero, add_zero, mul_zero, zero_add] at h₀
  rw [abs_neg, abs_of_pos hu, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h₁
  have hi : IntervalIntegrable (fun v => cdf P g t (y-v)) volume 0 u :=
    Antitone.intervalIntegrable (fun _ _ hv => cdf_mono hg t (sub_le_sub_left hv y))
  have hj : IntervalIntegrable (fun v : ℝ => a - b*v) volume 0 u :=
    (show Continuous (fun v : ℝ => a - b*v) by fun_prop).intervalIntegrable _ _
  have herr : |∫ v in (0 : ℝ)..u, cdf P g t (y-v) - (a - b*v)| ≤ (E+η)*u := by
    rw [← Real.norm_eq_abs]
    convert intervalIntegral.norm_integral_le_of_norm_le_const (C := E+η)
      (a := 0) (b := u) (f := fun v => cdf P g t (y-v) - (a - b*v)) ?_ using 1
    · simp [abs_of_pos hu]
    intro v hv
    rw [Set.uIoc_of_le hu.le] at hv
    have hh := h (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [abs_neg, abs_of_pos hv.1, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hh
    rw [Real.norm_eq_abs]
    exact hh.trans (add_le_add_left (mul_le_of_le_one_right hE (hv.2.trans hu')) _)
  have hidr : IntervalIntegrable (fun x : ℝ => x) volume 0 u :=
    continuous_id.intervalIntegrable 0 u
  rw [intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_sub intervalIntegrable_const (hidr.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_id, smul_eq_mul] at herr
  have h₃ : |u * (cdf P g t (y + (1-u)/2) - (a + b*((1-u)/2)))| ≤ u*(E+η) := by
    rw [abs_mul, abs_of_pos hu]
    refine mul_le_mul_of_nonneg_left (h₂.trans ?_) hu.le
    gcongr
    exact mul_le_of_le_one_right hE (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [discrepancy, jump _ _ _ _ _ hu.le, abs_le]
  rw [abs_le] at h₀ h₁ h₃ herr
  constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₃.1,h₃.2,herr.1,herr.2,
    mul_le_of_le_one_left hη hu',mul_nonneg hu.le hE]

lemma step_bound (hg : Good P g) (t : ℕ → ℝ) (hu : 0 < u) (hu' : u ≤ 1) (y : ℝ) :
    |discrepancy P g t u y| ≤
    u * (cdf P g t (y + (1-u)/2) - cdf P g t (y-u)) +
      (cdf P g t y - cdf P g t (y-u)) := by
  have hpoint (x : ℝ) :
      |u * (if x < y+(1-u)/2 then 1 else 0) - (L (y-x)-L (y-u-x))| ≤
        u * ((if x < y+(1-u)/2 then (1:ℝ) else 0) - (if x < y-u then 1 else 0)) +
          ((if x < y then (1:ℝ) else 0) - (if x < y-u then 1 else 0)) := by
    unfold L
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  unfold discrepancy diffMean cdf
  simp only [← scale, ← sub, ← add]
  rw [abs_le]
  refine ⟨?_, mono hg fun x => (abs_le.mp (hpoint x)).2⟩
  rw [← neg_one_mul, ← scale]
  exact mono hg fun x => by rw [neg_one_mul]; exact (abs_le.mp (hpoint x)).1

lemma envelope_move (hk : 1 ≤ κ) {x v : ℝ} (h : |v-x| ≤ √κ) :
    envelope κ v ≤ exp 1 * envelope κ x := by
  have hs : 0 < √κ := sqrt_pos.mpr (by linarith)
  have ha : |(x-κ)/√κ| ≤ |(v-κ)/√κ| + 1 := by
    rw [abs_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    linarith [abs_sub_le x v κ, abs_sub_comm v x]
  rw [envelope, envelope, ← exp_add, exp_le_exp]
  linarith

end Loss
end
end LargeSieve
