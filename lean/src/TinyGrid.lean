import Prefix

/-! A finite right-endpoint average for the short jumps in FirstHit, §3. -/
namespace LargeSieve.Tiny
open Finset
noncomputable section

def jump (u z : ℝ) : ℝ := if 0 < z ∧ z ≤ u then 1 else 0

private def ramp (u z : ℝ) : ℝ := min (2 * u) (max 0 (z + u))

/- Widen the interval on the left by `u` so every mesh cell whose right
   endpoint lies in `(0,u]` contributes a full step to the increment. -/
private lemma increment {u d : ℝ} (hd : 0 < d) (hdu : d ≤ u) (z : ℝ) :
    d * jump u (z + d) ≤ ramp u (z + d) - ramp u z := by
  unfold jump ramp
  split
  · next h =>
    rw [max_eq_right (by linarith [h.1] : 0 ≤ z + d + u),
      max_eq_right (by linarith [h.1] : 0 ≤ z + u),
      min_eq_right (by linarith [h.2] : z + d + u ≤ 2 * u),
      min_eq_right (by linarith [h.2] : z + u ≤ 2 * u)]
    linarith
  · rw [mul_zero, sub_nonneg]
    exact min_le_min le_rfl (max_le_max le_rfl (by linarith))

def point (a d : ℝ) (i : ℕ) : ℝ := a + (i : ℝ) * d

lemma steps {n : ℕ} {d u : ℝ} (hd : 0 < d) (hdu : d ≤ u)
    (hshort : (n : ℝ) * d ≤ 1) (a x : ℝ) :
    d * (∑ i ∈ range n, (u + jump u (point a d (i + 1) - x))) ≤ 3 * u := by
  let F := fun i => ramp u (point a d i - x)
  have hu := hd.trans_le hdu
  have hsum : d * (∑ i ∈ range n, jump u (point a d (i + 1) - x)) ≤ F n - F 0 := by
    rw [mul_sum, ← sum_range_sub F]
    refine sum_le_sum fun i _ => ?_
    have he : point a d (i + 1) - x = point a d i - x + d := by
      simp only [point, Nat.cast_add, Nat.cast_one]
      ring
    unfold F
    rw [he]
    exact increment hd hdu _
  have ha : 0 ≤ F 0 := le_min (by positivity) (le_max_left _ _)
  have hb : F n ≤ 2 * u := min_le_left _ _
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add]
  linarith only [ha, hb, hsum, mul_le_mul_of_nonneg_right hshort hu.le]

lemma mesh {P : Factors} {t : ℕ → ℝ} {a b : ℝ}
    (ht : ∀ p ∈ P, 0 < t p ∧ t p < 1) (hab : a < b) :
    ∃ (n : ℕ) (d : ℝ), 0 < n ∧ 0 < d ∧ (n : ℝ) * d = b - a ∧ ∀ p ∈ P, d ≤ t p := by
  have hp := sub_pos.mpr hab
  have nonneg (p : ℕ) (h : p ∈ P) : 0 ≤ (b - a) / t p :=
    (div_pos hp (ht p h).1).le
  obtain ⟨n, hn⟩ := exists_nat_gt (∑ p ∈ P, (b - a) / t p)
  have hn' : 0 < (n : ℝ) := (sum_nonneg nonneg).trans_lt hn
  refine ⟨n, (b - a) / n, Nat.cast_pos.mp hn', div_pos hp hn',
    mul_div_cancel₀ _ hn'.ne', fun p h => ?_⟩
  rw [div_le_iff₀ hn', mul_comm]
  exact (div_le_iff₀ (ht p h).1).mp ((single_le_sum nonneg h).trans hn.le)

lemma select {n : ℕ} {a b d C : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hmesh : (n : ℝ) * d = b - a) (f : ℝ → ℝ)
    (havg : d * (∑ i ∈ range n, f (point a d (i + 1))) ≤ C) :
    ∃ r ∈ Set.Icc a b, f r ≤ C / (b - a) := by
  have hab : 0 < b - a := hmesh ▸ mul_pos (Nat.cast_pos.mpr hn) hd
  by_contra! h
  have hlt : (∑ _i ∈ range n, C / (b - a)) <
      ∑ i ∈ range n, f (point a d (i + 1)) := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') fun i hi => h _ ?_
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi : i < n)
    unfold point
    exact ⟨le_add_of_nonneg_right (by positivity), by
      linarith only [mul_le_mul_of_nonneg_right hi' hd.le, hmesh]⟩
  have bad := (mul_lt_mul_of_pos_left hlt hd).trans_le havg
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_comm d, hmesh,
    mul_div_cancel₀ _ hab.ne'] at bad
  exact lt_irrefl _ bad

end
end LargeSieve.Tiny
