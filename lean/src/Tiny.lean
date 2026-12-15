import Reduction
import TinyBound

/-! Simultaneous radius selection for all labels with cost below `δ`. -/
namespace LargeSieve
open Finset
noncomputable section

variable {κ ε a b δ : ℝ} {P : Factors} {g t : ℕ → ℝ}

namespace Tiny

lemma charge_bound (hg : Good P g) {p : ℕ} (ht : 0 < t p ∧ t p ≤ 1) (r : ℝ) :
    charge P g t r p ≤ mean (P.erase p) g t (fun x => t p + jump (t p) (r - x)) := by
  rw [charge, Moment.split_at hg]
  refine Moment.mono (Moment.restrict hg (filter_subset _ _)) fun x => ?_
  have hA : Good (earlier P p) g := Moment.restrict hg (filter_subset _ _)
  simp only [← sub_sub]
  exact conditional hA ht t (r - x)

lemma charge_average (hg : Good P g) {p : ℕ} (ht : 0 < t p ∧ t p ≤ 1)
    {n : ℕ} {d : ℝ} (hd : 0 < d) (hp : d ≤ t p) (hs : (n : ℝ) * d ≤ 1) (a : ℝ) :
    d * (∑ i ∈ range n, charge P g t (point a d (i + 1)) p) ≤ 3 * t p := by
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => charge_bound hg ht (point a d (i + 1))) hd.le).trans ?_
  exact average_mean (Moment.restrict hg (erase_subset p P)) t
    (fun i x => t p + jump (t p) (point a d (i + 1) - x)) (steps hd hp hs a)

end Tiny

theorem tiny_radius_three (h : Regular κ ε P g t) (hab : a < b) (hshort : b - a ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ r ∈ Set.Icc a b, (∑ p ∈ P with t p < δ, varWeight g p * charge P g t r p) ≤
      3 * (κ * δ + ε) / (b - a) := by
  obtain ⟨n, d, hn, hd, hmesh, hp⟩ := Tiny.mesh h.cost hab
  have hs := hmesh.trans_le hshort
  refine Tiny.select hn hd hmesh
    (fun r => ∑ p ∈ P with t p < δ, varWeight g p * charge P g t r p) ?_
  have hmass := sub_le_iff_le_add'.mp (abs_le.mp (h.discrepancy δ ⟨hδ.le, hδ1⟩)).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 3))
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun p hmem => ?_
  have hP := (mem_filter.mp hmem).1
  have ht := h.cost p hP
  have havg := Tiny.charge_average h.good ⟨ht.1, ht.2.le⟩ hd (hp p hP) hs a
  rw [← mul_sum, mul_left_comm d]
  exact (mul_le_mul_of_nonneg_left havg (Moment.var_nonneg h.good hP)).trans
    ((mul_le_mul_of_nonneg_right (Moment.var_le h.good hP)
      (mul_nonneg (by norm_num) ht.1.le)).trans_eq (by ring))

theorem tiny_radius (h : Regular κ ε P g t) (hab : a < b) (hshort : b - a ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ r ∈ Set.Icc a b, (∑ p ∈ P with t p < δ, varWeight g p * charge P g t r p) ≤
      100 * (κ * δ + ε) / (b - a) := by
  obtain ⟨r, hr, hval⟩ := tiny_radius_three h hab hshort hδ hδ1
  have hmass : 0 ≤ κ * δ + ε :=
    (sum_nonneg fun _ hp => h.mass (mem_filter.mp hp).1).trans
      (sub_le_iff_le_add'.mp (abs_le.mp (h.discrepancy δ ⟨hδ.le, hδ1⟩)).2)
  exact ⟨r, hr, hval.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hmass) (sub_pos.mpr hab).le)⟩

end
end LargeSieve
