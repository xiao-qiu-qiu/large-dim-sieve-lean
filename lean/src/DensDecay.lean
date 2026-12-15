import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A polynomial comparison for the squared modulus of the characteristic function. -/

open Real Set

namespace LargeSieve.Density

variable {κ : ℝ} {E : ℝ → ℝ}

private theorem weighted_antitone (hc : Continuous E) (hn : ∀ t, 0 ≤ E t)
    (hd : ∀ t, 0 < t → HasDerivAt E (-(2 * κ * (1 - cos t) * E t) / t) t)
    {a b : ℝ} (ha : 0 ≤ a) {W : ℝ → ℝ} (hw : Continuous W)
    (h : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt W v t ∧ 0 ≤ W t ∧
      6 * t * v ≤ 2 * κ * (1 - cos t) * W t) :
    AntitoneOn (fun t => (W t)^6 * E t) (Icc a b) := by
  have step (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      ∃ v, HasDerivAt (fun s => (W s)^6 * E s) v t ∧ v ≤ 0 := by
    rw [interior_Icc] at ht
    have ht0 := ha.trans_lt ht.1
    obtain ⟨v, hv, hw0, hb⟩ := h t ht
    refine ⟨_, (hv.pow 6).mul (hd _ ht0), ?_⟩
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply]
    calc
      _ = (W t)^5 * E t * (6 * t * v - 2 * κ * (1 - cos t) * W t) / t := by
        field_simp
        ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (hn t))
          (sub_nonpos.mpr hb)) ht0.le
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((hw.pow 6).mul hc).continuousOn
  · intro t ht
    obtain ⟨_, h', _⟩ := step t ht
    exact h'.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_, h', hv⟩ := step t ht
    exact h'.deriv.trans_le hv

/-- At high frequencies use `t - sin t` in the weight. Its derivative vanishes
at precisely the points where the differential equation gives no dissipation. -/
theorem energy_bound (hk : 12 ≤ κ) (hc : Continuous E) (hn : ∀ t, 0 ≤ E t)
    (hz : E 0 = 1)
    (hd : ∀ t, 0 < t → HasDerivAt E (-(2 * κ * (1 - cos t) * E t) / t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ((1 + κ * t^2) / 4)^6 * E t ≤ 64^6 := by
  have hk0 : 0 ≤ κ := by linarith
  have small (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) :
      (64 + κ * x^2)^6 * E x ≤ 64^6 := by
    have hm : AntitoneOn (fun z => (64 + κ * z^2)^6 * E z) (Icc (0 : ℝ) 2) := by
      refine weighted_antitone hc hn hd le_rfl
        (W := fun z => 64 + κ * z^2) (by fun_prop) ?_
      intro z hz'
      refine ⟨_, (((hasDerivAt_id' z).pow 2).const_mul κ).const_add 64,
        by positivity, ?_⟩
      have hcos := cos_le_one_sub_mul_cos_sq (x := z)
        (by rw [abs_of_pos hz'.1]; exact hz'.2.le.trans two_le_pi)
      have hpi : (1 : ℝ) / 8 ≤ 2 / π^2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [pi_le_four, pi_pos]
      have hlow : 6 * z^2 ≤ (1 - cos z) * 64 := by
        nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg z)]
      have hh := hlow.trans (mul_le_mul_of_nonneg_left
        (show (64 : ℝ) ≤ 64 + κ * z^2 by exact le_add_of_nonneg_right (by positivity))
          (sub_nonneg.mpr (cos_le_one z)))
      norm_num
      nlinarith only [mul_le_mul_of_nonneg_left hh hk0]
    simpa [hz] using hm (left_mem_Icc.mpr (by norm_num)) hx hx.1
  rcases le_total t 2 with h | h
  · refine le_trans ?_ (small t ⟨ht, h⟩)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hk0 (sq_nonneg t)]) 6) (hn t)
  have large (z : ℝ) (hz' : 2 ≤ z) : z / 2 ≤ z - sin z := by
    linarith [sin_le_one z]
  have hm : AntitoneOn (fun z => (64 + κ * (z - sin z)^2)^6 * E z) (Icc 2 t) := by
    refine weighted_antitone hc hn hd (by norm_num)
      (W := fun z => 64 + κ * (z - sin z)^2) (by fun_prop) ?_
    intro z hz'
    refine ⟨_, ((((hasDerivAt_id' z).sub (hasDerivAt_sin z)).pow 2).const_mul κ).const_add 64,
      by positivity, ?_⟩
    have hq := large z hz'.1.le
    have hq0 : 0 ≤ z - sin z := by linarith [hz'.1]
    have hq1 : 6 * z * (z - sin z) ≤ 64 + κ * (z - sin z)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (z - sin z)),
        mul_le_mul_of_nonneg_right hq hq0]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hq1
      (mul_nonneg hk0 (sub_nonneg.mpr (cos_le_one z)))]
  have hs : 0 ≤ sin 2 := sin_nonneg_of_nonneg_of_le_pi (by norm_num) two_le_pi
  refine le_trans ?_ (le_trans (hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h)
    (le_trans ?_ (small 2 ⟨by norm_num, le_rfl⟩)))
  · have hq := pow_le_pow_left₀ (by positivity) (large t h) 2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_left hq hk0]) 6) (hn t)
  · have hq := pow_le_pow_left₀ (by linarith [sin_le_one 2]) (sub_le_self 2 hs) 2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hq hk0) _) 6) (hn 2)

end LargeSieve.Density
