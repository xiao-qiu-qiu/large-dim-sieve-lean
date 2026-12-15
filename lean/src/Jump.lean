import Moment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LargeSieve.Moment
open Finset MeasureTheory
noncomputable section

private lemma step_integrable (x u y : ℝ) :
    IntervalIntegrable (fun v => if x < y-v then (1 : ℝ) else 0) volume 0 u := by
  have hm : Antitone (fun v : ℝ => if x < y-v then (1 : ℝ) else 0) := by
    intro a b h
    dsimp only
    split_ifs <;> linarith
  exact hm.intervalIntegrable

private lemma jump_at (x u y : ℝ) (hu : 0 ≤ u) :
    L (y-x) - L (y-u-x) =
    (∫ v in (0 : ℝ)..u, if x < y-v then (1 : ℝ) else 0) +
      ((if x < y then (1 : ℝ) else 0) - (if x < y-u then (1 : ℝ) else 0))/2 := by
  by_cases h : x < y-u
  · have he : (∫ v in (0 : ℝ)..u, if x < y-v then (1 : ℝ) else 0) = u := by
      trans ∫ _v in (0 : ℝ)..u, (1 : ℝ)
      · apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le hu] at hv
        exact ite_eq_left (by linarith [hv.2])
      simp
    rw [he]
    unfold L
    split_ifs <;> linarith
  by_cases h' : x < y
  · have he : (∫ v in (0 : ℝ)..u, if x < y-v then (1 : ℝ) else 0) = y-x := by
      have ha : y-x ∈ Set.Icc 0 u := ⟨by linarith, by linarith⟩
      trans ∫ v in (0 : ℝ)..u, Set.indicator {z | z ≤ y-x} (fun _ => (1 : ℝ)) v
      · apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne (y-x)] with v hv _
        simp only [Set.indicator, Set.mem_ofPred_eq]
        split_ifs <;> first | rfl | exfalso; apply hv; linarith
      rw [intervalIntegral.integral_indicator ha]
      simp
    rw [he]
    unfold L
    split_ifs <;> linarith
  have he : (∫ v in (0 : ℝ)..u, if x < y-v then (1 : ℝ) else 0) = 0 := by
    trans ∫ _v in (0 : ℝ)..u, (0 : ℝ)
    · apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hu] at hv
      exact ite_eq_right (by linarith [hv.1])
    simp
  rw [he]
  unfold L
  split_ifs <;> linarith

lemma jump (P : Factors) (g t : ℕ → ℝ) (y u : ℝ) (hu : 0 ≤ u) :
    diffMean P g t u y = (∫ v in (0 : ℝ)..u, cdf P g t (y-v)) +
      (cdf P g t y - cdf P g t (y-u))/2 := by
  simp only [diffMean, cdf, mean]
  rw [intervalIntegral.integral_finsetSum, ← sum_sub_distrib, sum_div, ← sum_add_distrib]
  · refine sum_congr rfl fun d _ => ?_
    rw [intervalIntegral.integral_const_mul, jump_at _ _ _ hu]
    ring
  exact fun d _ => (step_integrable (size t d) u y).const_mul _

def discrepancy (P : Factors) (g t : ℕ → ℝ) (u y : ℝ) : ℝ :=
  u * cdf P g t (y + (1-u)/2) - diffMean P g t u y

/-- A uniform affine approximation below the enlarged cutoff suffices.
    The coefficient of the slope vanishes for every `u`. -/
lemma affine_error {P : Factors} {g t : ℕ → ℝ} (hg : Good P g)
    {u y a b E : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (h : ∀ v ∈ Set.Icc (-u) ((1-u)/2), |cdf P g t (y+v) - (a + b*v)| ≤ E) :
    |discrepancy P g t u y| ≤ 3 * E := by
  have h₀ := h 0 ⟨by linarith, by linarith⟩
  have h₁ := h (-u) ⟨le_rfl, by linarith⟩
  have h₂ := h ((1-u)/2) ⟨by linarith, le_rfl⟩
  have hE := (abs_nonneg _).trans h₀
  have hi : IntervalIntegrable (fun v => cdf P g t (y-v)) volume 0 u :=
    Antitone.intervalIntegrable (fun _ _ hv => cdf_mono hg t (sub_le_sub_left hv y))
  have hj : IntervalIntegrable (fun v : ℝ => a - b*v) volume 0 u :=
    (show Continuous (fun v : ℝ => a - b*v) by fun_prop).intervalIntegrable _ _
  have herr : |∫ v in (0 : ℝ)..u, cdf P g t (y-v) - (a - b*v)| ≤ E*u := by
    rw [← Real.norm_eq_abs]
    convert intervalIntegral.norm_integral_le_of_norm_le_const (C := E)
      (a := 0) (b := u) (f := fun v => cdf P g t (y-v) - (a - b*v)) ?_ using 1
    · simp [abs_of_pos hu]
    intro v hv
    rw [Set.uIoc_of_le hu.le] at hv
    have hh := h (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    simpa only [Real.norm_eq_abs, mul_neg, sub_eq_add_neg] using hh
  have hidr : IntervalIntegrable (fun x : ℝ => x) volume 0 u :=
    continuous_id.intervalIntegrable 0 u
  rw [intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_sub intervalIntegrable_const (hidr.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_id, smul_eq_mul] at herr
  simp only [add_zero, mul_zero, ← sub_eq_add_neg] at h₀ h₁
  rw [discrepancy, jump _ _ _ _ _ hu.le, abs_le]
  have h₃ : |u * (cdf P g t (y + (1-u)/2) - (a + b*((1-u)/2)))| ≤ u*E := by
    rw [abs_mul, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left h₂ hu.le
  rw [abs_le] at h₀ h₁ h₃ herr
  constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₃.1,h₃.2,herr.1,herr.2,
    mul_le_of_le_one_left hE hu']

end
end LargeSieve.Moment
