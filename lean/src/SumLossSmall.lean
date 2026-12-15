import Reduction

/-! Conditional second-moment control of the small-label defect. -/
namespace LargeSieve
open Finset Real
noncomputable section

variable {K κ η : ℝ} {P : Factors} {g t : ℕ → ℝ} {p : ℕ}

namespace SumLoss

private lemma pointwise {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (x y c : ℝ) :
    2 * c * (u * (if x < y + (1-u)/2 then 1 else 0) - (L (y-x) - L (y-u-x))) -
      c^2 * (if x < y + (1-u)/2 then 1 else 0) ≤
      u^2 + ((if x < y then 1 else 0) - (if x < y-u then 1 else 0)) := by
  by_cases hx : x < y + (1-u)/2
  · rw [ite_eq_left hx, mul_one, mul_one]
    refine le_trans (show _ ≤ (u - (L (y-x) - L (y-u-x)))^2 from
      by linarith only [sq_nonneg (c - (u - (L (y-x) - L (y-u-x))))]) ?_
    simp only [L, sub_pos]
    by_cases h : x < y-u
    · simp only [h, show x < y by linarith, ↓reduceIte]
      nlinarith [sq_nonneg u]
    rw [ite_eq_right h]
    split
    · next hy =>
      have hsq : (u - (y-x+1/2 - 0)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
        rw [sq_le_sq, abs_one, abs_le]
        constructor <;> linarith
      linarith only [hsq, sq_nonneg u]
    · simp
  · simp only [L, sub_pos, ite_eq_right hx, ite_eq_right (show ¬x < y by linarith),
      ite_eq_right (show ¬x < y-u by linarith)]
    simpa using sq_nonneg u

lemma defect_bound (hg : Good P g) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (t : ℕ → ℝ) (y : ℝ) :
    defect P g t u y ≤ u^2 + (cdf P g t y - cdf P g t (y-u)) := by
  let F := cdf P g t (y + (1-u)/2)
  let m := u * F - diffMean P g t u y
  have ev (c : ℝ) : 2*c*m - c^2*F ≤ u^2 + (cdf P g t y - cdf P g t (y-u)) := by
    unfold m F cdf diffMean
    rw [← Moment.scale, ← Moment.sub, ← Moment.scale, ← Moment.scale, ← Moment.sub]
    conv_rhs => rw [← Moment.const hg t (u^2), ← Moment.sub, ← Moment.add]
    exact Moment.mono hg fun x => pointwise hu hu' x y c
  have eq : m^2 / F = 2*(m/F)*m - (m/F)^2*F := by
    by_cases h : F = 0
    · simp [h]
    field_simp
    ring
  exact eq.trans_le (ev _)

lemma charge_bound (hg : Good P g) (hu : 0 < t p) (hu' : t p ≤ 1) (r : ℝ) :
    charge P g t r p ≤ (t p)^2 + (cdf (P.erase p) g t r - cdf (P.erase p) g t (r-t p)) := by
  have hA : Good (earlier P p) g := Moment.restrict hg (filter_subset _ _)
  have hB : Good (later P p) g := Moment.restrict hg (filter_subset _ _)
  rw [charge, cdf, cdf, Moment.split_at hg, Moment.split_at hg,
    ← Moment.const hB t ((t p)^2), ← Moment.sub, ← Moment.add]
  refine Moment.mono hB fun x => ?_
  simp only [← lt_sub_iff_add_lt', sub_right_comm r (t p) x]
  exact defect_bound hA hu hu' t (r-x)

end SumLoss

theorem small_charge (hg : Good P g) (hK : 1 ≤ K) (hk : 4 ≤ κ)
    (hu : 0 < t p) (hu' : t p < 1/κ) (he : η ≤ t p / √κ)
    (hw : ∀ a b : ℝ, a ≤ b →
      cdf (P.erase p) g t b - cdf (P.erase p) g t a ≤ K/√κ * (b-a) + 2*η)
    (r : ℝ) : charge P g t r p ≤ 10*K*(t p / √κ) := by
  have hk0 : 0 < κ := by linarith
  have hs := sqrt_pos.mpr hk0
  have hsk : √κ ≤ κ := sqrt_le_iff.mpr ⟨hk0.le, by nlinarith⟩
  have ht := hu'.le.trans (one_div_le_one_div_of_le hs hsk)
  have hu1 : t p ≤ 1 := hu'.le.trans ((div_le_iff₀ hk0).mpr (by linarith))
  have hsq : (t p)^2 ≤ t p / √κ := by
    rw [sq, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ht hu.le
  have hw' := hw (r - t p) r (sub_le_self _ hu.le)
  rw [sub_sub_cancel, div_mul_eq_mul_div, mul_div_assoc] at hw'
  have hpos := div_pos hu hs
  refine (SumLoss.charge_bound hg hu hu1 r).trans ?_
  linarith only [hw', he, hsq, hpos, mul_le_mul_of_nonneg_right hK hpos.le]

end
end LargeSieve
