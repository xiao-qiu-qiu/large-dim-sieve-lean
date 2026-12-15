import Prefix
import Reduction

/-! Concentration of the later labels from the erased distribution. -/
namespace LargeSieve.Tail
open Finset Real
noncomputable section

variable {κ ε η K v : ℝ} {P : Factors} {g t : ℕ → ℝ} {p : ℕ}

private lemma earlier_variance (hk : 4 ≤ κ) (h : Regular κ ε P g t)
    (he : ε ≤ 1/8) (hp : p ∈ P) (hu : 1 / κ ≤ t p) :
    mean (earlier P p) g t (fun y => (center (earlier P p) g t - y)^2) ≤
      2 * (t p * √κ)^2 := by
  have hpos : 0 < κ := by linarith
  have ht := h.cost p hp
  have hsub : earlier P p ⊆ P.filter (fun i => t i ≤ t p) := by
    intro i hi
    obtain ⟨hi, hlt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, h.sorted i hi p hp hlt⟩
  have hc : center (earlier P p) g t ≤ κ * t p + ε :=
    (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ hi _ => h.mass (mem_filter.mp hi).1)).trans (h.weak_prefix _ ⟨ht.1.le, ht.2.le⟩)
  have hcen : center (earlier P p) g t ≤ 2 * κ * t p := by
    linarith only [hc, he, (div_le_iff₀ hpos).mp hu]
  have hA : Good (earlier P p) g := Moment.restrict h.good (filter_subset _ _)
  rw [Moment.variance hA]
  calc
    _ ≤ center (earlier P p) g t * t p := by
      rw [center, sum_mul]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi, hlt⟩ := mem_filter.mp hi
      calc
        _ ≤ g i * t i ^ 2 := mul_le_mul_of_nonneg_right (Moment.var_le h.good hi) (sq_nonneg _)
        _ = g i * t i * t i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h.sorted i hi p hp hlt) (h.mass hi)
    _ ≤ 2 * κ * t p * t p := mul_le_mul_of_nonneg_right hcen ht.1.le
    _ = _ := by rw [mul_pow, sq_sqrt hpos.le]; ring

private def window (c v x : ℝ) : ℝ :=
  (if x < c + 12 * v then 1 else 0) - (if x < c - 12 * v then 1 else 0)

private lemma window_nonneg (hv : 0 < v) (c x : ℝ) : 0 ≤ window c v x := by
  unfold window
  split_ifs <;> linarith

private lemma chebyshev (hv : 0 < v) (hg : Good P g)
    (hvar : mean P g t (fun y => (center P g t - y)^2) ≤ 2 * v ^ 2)
    {r x : ℝ} (hx : |r - x| < 10 * v) :
    1 ≤ 2 * mean P g t (fun y => window (r + center P g t) v (x + y)) := by
  let m := center P g t
  have hpt (y : ℝ) :
      4 * v^2 ≤ (m - y)^2 + 4 * v^2 * window (r + m) v (x+y) := by
    by_cases hy : |m - y| < 2 * v
    · obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx
      obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
      have hi : window (r + m) v (x+y) = 1 := by
        rw [window, ite_eq_left (by linarith : x + y < r + m + 12 * v),
          ite_eq_right (by linarith : ¬ x + y < r + m - 12 * v)]
        norm_num
      rw [hi, mul_one]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * v) (le_of_not_gt hy) 2
    rw [sq_abs] at hs
    exact le_add_of_le_of_nonneg (by linarith only [hs])
      (mul_nonneg (by positivity) (window_nonneg hv _ _))
  have hm := Moment.mono (t := t) hg hpt
  rw [Moment.const hg, Moment.add, Moment.scale] at hm
  unfold m at hm
  apply le_of_mul_le_mul_left _ (show 0 < 2 * v^2 by positivity)
  linarith only [hm, hvar]

lemma later_window (K : ℝ) (hk : 4 ≤ κ) (hη : η ≤ 1 / κ)
    (h : Regular κ ε P g t) (he : ε ≤ 1/8) (hp : p ∈ P) (hu : 1 / κ ≤ t p)
    (hc : ∀ a b : ℝ, a ≤ b →
      cdf (P.erase p) g t b - cdf (P.erase p) g t a ≤ K / √κ * (b-a) + 2*η)
    (r : ℝ) :
    mean (later P p) g t (fun x => if |r - x| < 10 * (t p * √κ) then 1 else 0) ≤
      (48 * K + 4) * t p := by
  have hk' : 0 < κ := by linarith
  have hv := mul_pos (h.cost p hp).1 (sqrt_pos.mpr hk')
  have hA : Good (earlier P p) g := Moment.restrict h.good (filter_subset _ _)
  have hB : Good (later P p) g := Moment.restrict h.good (filter_subset _ _)
  let v := t p * √κ
  let c := r + center (earlier P p) g t
  have hw : mean (P.erase p) g t (window c v) ≤ 24 * K * t p + 2 * t p := by
    have hle : c - 12 * v ≤ c + 12 * v := by unfold v; linarith only [hv]
    have ha := hc _ _ hle
    have eq : K / √κ * (c + 12 * v - (c - 12 * v)) = 24 * K * t p := by
      have hs := sqrt_pos.mpr hk'
      unfold v
      field_simp
      ring
    rw [eq] at ha
    unfold window
    rw [Moment.sub]
    exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hη.trans hu) (by norm_num)))
  calc
    _ ≤ 2 * mean (P.erase p) g t (window c v) := by
      rw [Moment.split_at h.good, ← Moment.scale]
      refine Moment.mono hB fun x => ?_
      split
      · exact chebyshev hv hA (earlier_variance hk h he hp hu) ‹_›
      · exact mul_nonneg (by norm_num) (Moment.nonneg hA fun y => window_nonneg hv _ _)
    _ ≤ _ := by linarith only [hw]

end
end LargeSieve.Tail
