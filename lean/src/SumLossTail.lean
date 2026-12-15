import Prefix

/-! Dyadic summation of the inverse-cost tail from the first-moment discrepancy. -/
namespace LargeSieve.SumLoss
open Finset
noncomputable section

variable {κ ε x : ℝ} {P Q : Factors} {g t : ℕ → ℝ}

lemma mass_below (h : Regular κ ε P g t) (hk : 0 < κ) (hx : 0 < x)
    (hQ : Q ⊆ P) (hlt : ∀ p ∈ Q, t p < x) :
    (∑ p ∈ Q, g p * t p) ≤ κ * x + ε := by
  by_cases hx1 : x ≤ 1
  · have sub : Q ⊆ P.filter (fun p => t p < x) :=
      fun p hp => mem_filter.mpr ⟨hQ hp, hlt p hp⟩
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ hp _ => h.mass (mem_filter.mp hp).1)).trans
      (sub_le_iff_le_add'.mp (abs_le.mp (h.discrepancy x ⟨hx.le, hx1⟩)).2)
  have hs : (∑ p ∈ Q, g p * t p) ≤ center P g t :=
    sum_le_sum_of_subset_of_nonneg hQ fun _ hp _ => h.mass hp
  linarith only [hs, (abs_le.mp h.center_close).2, mul_le_mul_of_nonneg_left
    (le_of_not_ge hx1) hk.le]

private lemma band (h : Regular κ ε P g t) (hk : 0 < κ) (he : ε ≤ 1 / 8)
    (hx : 0 < x) (hxk : 1 ≤ κ * x) (hQ : Q ⊆ P)
    (hb : ∀ p ∈ Q, x ≤ t p ∧ t p < 2 * x) :
    (∑ p ∈ Q, g p / t p) ≤ 3 * κ / x := by
  have hs := mass_below h hk (show 0 < 2 * x by positivity) hQ fun p hp => (hb p hp).2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ Q, g p * t p := by
      refine sum_le_sum fun p hp => ?_
      have ht := (h.cost p (hQ hp)).1
      rw [div_mul_eq_mul_div, div_le_iff₀ ht, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (hb p hp).1 2)
        (h.good p (hQ hp)).1
    _ ≤ 3 * κ * x := by linarith only [hs, he, hxk]
    _ = _ := by field_simp

/-- Each doubling contributes at most `3κ/x` and halves the remaining bound. -/
theorem tail (h : Regular κ ε P g t) (hk : 0 < κ) (he : ε ≤ 1 / 8)
    (hx : 0 < x) (hxk : 1 ≤ κ * x) :
    (∑ p ∈ P with x ≤ t p, g p / t p) ≤ 6 * κ / x := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / x) (by norm_num : (1 : ℝ) < 2)
  have htop := (div_lt_iff₀ hx).mp hn
  clear hn
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_mul] at htop
    have hempty : P.filter (fun p => x ≤ t p) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun p hp => ((h.cost p hp).2.trans htop).not_ge
    rw [hempty, sum_empty]
    positivity
  | succ n ih =>
    have top : 1 < 2 ^ n * (2 * x) := by rwa [pow_succ, mul_assoc] at htop
    have rest := ih (show 0 < 2 * x by positivity) (by linarith only [hxk]) top
    let Q := P.filter fun p => x ≤ t p
    have eq : Q.filter (fun p => ¬t p < 2 * x) = P.filter (fun p => 2 * x ≤ t p) := by
      ext p
      simp only [Q, mem_filter, not_lt]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith only [h.2, hx]⟩, h.2⟩⟩
    rw [← sum_filter_add_sum_filter_not Q (fun p => t p < 2 * x), eq]
    have near : (∑ p ∈ Q with t p < 2 * x, g p / t p) ≤ 3 * κ / x := by
      refine band h hk he hx hxk ((filter_subset _ _).trans (filter_subset _ _)) ?_
      intro p hp
      obtain ⟨hpQ, hlt⟩ := mem_filter.mp hp
      exact ⟨(mem_filter.mp hpQ).2, hlt⟩
    exact (add_le_add near rest).trans_eq (by ring)

end
end LargeSieve.SumLoss
