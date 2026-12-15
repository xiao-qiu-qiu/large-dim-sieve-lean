import TailA

/-! An exponential tail estimate by translating the kernel two ways. -/
namespace LargeSieve
open Finset Real
noncomputable section
namespace Tail

private def kernel (v r x : ℝ) := exp (-|(r - x) / v| / 5)

private lemma decay {z w : ℝ} (he : |z| = |w| + 10) :
    exp (-|z| / 5) ≤ (1/3) * exp (-|w| / 5) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp 2) (exp_pos (-|z| / 5)).le
  rw [← exp_add, show 2 + -|z| / 5 = -|w| / 5 by rw [he]; ring] at h
  linarith only [h]

private lemma translate {v : ℝ} (hv : 0 < v) (r x : ℝ) :
    kernel v r x ≤ (if |r - x| < 10 * v then 1 else 0) +
      (1/3) * (kernel v (r - 10*v) x + kernel v (r + 10*v) x) := by
  have hleft : 0 < kernel v (r - 10*v) x := exp_pos _
  have hright : 0 < kernel v (r + 10*v) x := exp_pos _
  split
  next =>
    exact le_add_of_le_of_nonneg (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by norm_num)))
      (by positivity)
  next h =>
    rw [zero_add]
    rcases le_abs.mp (le_of_not_gt h) with h | h
    · have hz : 10 ≤ (r-x) / v := (le_div_iff₀ hv).mpr h
      refine le_trans (decay (z := (r-x)/v) (w := (r-10*v-x)/v) ?_)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hright.le) (by norm_num))
      rw [show (r-10*v-x)/v = (r-x)/v - 10 by field_simp; ring,
        abs_of_nonneg (by linarith only [hz] : 0 ≤ (r-x)/v),
        abs_of_nonneg (sub_nonneg.mpr hz)]
      ring
    · have hz : (r-x) / v ≤ -10 := (div_le_iff₀ hv).mpr (by linarith only [h])
      refine le_trans (decay (z := (r-x)/v) (w := (r+10*v-x)/v) ?_)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hleft.le) (by norm_num))
      rw [show (r+10*v-x)/v = (r-x)/v + 10 by field_simp; ring,
        abs_of_nonpos (by linarith only [hz] : (r-x)/v ≤ 0),
        abs_of_nonpos (by linarith only [hz] : (r-x)/v + 10 ≤ 0)]
      ring

/-- The translated kernels each cost at most a third of the supremum. -/
lemma kernel_bound {P : Factors} {g t : ℕ → ℝ} {v M : ℝ}
    (hg : Good P g) (hv : 0 < v)
    (hc : ∀ r : ℝ, mean P g t (fun x => if |r - x| < 10 * v then 1 else 0) ≤ M)
    (r : ℝ) : mean P g t (kernel v r) ≤ 3 * M := by
  let F (a : ℝ) := mean P g t (kernel v a)
  let S := sSup (Set.range F)
  have hb : BddAbove (Set.range F) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact Moment.bound hg fun x => exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by norm_num))
  have hsup (a : ℝ) : F a ≤ S := le_csSup hb (Set.mem_range_self a)
  have hS : S ≤ M + (1/3) * (S + S) := by
    refine csSup_le (Set.range_nonempty F) ?_
    rintro _ ⟨a, rfl⟩
    have hm := Moment.mono (t := t) hg (translate hv a)
    rw [Moment.add, Moment.scale, Moment.add] at hm
    exact hm.trans (add_le_add (hc a) (mul_le_mul_of_nonneg_left
      (add_le_add (hsup _) (hsup _)) (by norm_num)))
  exact (hsup r).trans (by linarith only [hS])

end Tail

theorem successor_tail (K : ℝ) (hK : 1 ≤ K) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {κ ε η : ℝ} {P : Factors} {g t : ℕ → ℝ} {p : ℕ},
      4 ≤ κ → 0 ≤ η → η ≤ 1/κ → Regular κ ε P g t → ε ≤ 1/8 → p ∈ P → 1/κ ≤ t p →
      (∀ a b : ℝ, a ≤ b → cdf (P.erase p) g t b - cdf (P.erase p) g t a ≤
        K / √κ * (b-a) + 2*η) →
      ∀ r : ℝ, mean (later P p) g t (fun x => Real.exp (-|((r-x)/t p-κ)/√κ|/5)) ≤
        H * t p := by
  refine ⟨144 * K + 12, by linarith, ?_⟩
  intro κ ε η P g t p hk _ hη h he hp hu hc r
  have hB : Good (later P p) g := Moment.restrict h.good (filter_subset _ _)
  have ht := (h.cost p hp).1
  have hs := sqrt_pos.mpr (show 0 < κ by linarith)
  have hb := Tail.kernel_bound hB (mul_pos ht hs)
    (Tail.later_window K hk hη h he hp hu hc) (r - κ * t p)
  have eq (x : ℝ) : ((r-x)/t p-κ)/√κ = (r - κ * t p - x) / (t p * √κ) := by
    field_simp
    ring
  simp_rw [eq]
  exact hb.trans_eq (by ring)

end
end LargeSieve
