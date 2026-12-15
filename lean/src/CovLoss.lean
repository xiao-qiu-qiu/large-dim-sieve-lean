import CovInterval

/-! Restriction to the given primes, and the large-prime union bound. -/

namespace LargeSieve.Coverage
open Finset

variable {k : ℕ}

/-- Use each residue once and put no forbidden classes at primes outside `P`. -/
theorem normalize (P : Finset ℕ) (bad : ℕ → Finset ℤ)
    (hb : ∀ p ∈ P, (bad p).card ≤ min (p - 1) k) :
    ∃ reps, Classes k reps ∧ ∀ p ∈ P, ∀ b ∈ bad p, b % (p : ℤ) ∈ reps p := by
  let reps (p : ℕ) := if p ∈ P then (bad p).image (· % (p : ℤ)) else ∅
  refine ⟨reps, fun p hp => ?_, ?_⟩
  · unfold reps
    split
    · rename_i h
      refine ⟨card_image_le.trans (hb p h), ?_⟩
      intro b hb'
      obtain ⟨v, _, rfl⟩ := mem_image.mp hb'
      have hpos := Int.natCast_pos.mpr hp.pos
      exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    · simp
  intro p hp b hb'
  rw [show reps p = _ from ite_eq_left hp]
  exact mem_image_of_mem _ hb'

private theorem single_large_prime (a : ℤ) (m p : ℕ) (hp : p.Prime)
    (z : ℝ) (hz : 0 < z) (hzm : z ≤ m) (hzp : z ≤ p) (bad : ℕ → Finset ℤ)
    (hb : Classes k bad) :
    (#{n ∈ Ico a (a + m) | n % (p : ℤ) ∈ bad p} : ℝ) ≤ 2 * k * m / z := by
  have hcard : (bad p).card ≤ k := (hb p hp).1.trans (min_le_right _ _)
  have hc := crt_count (k := k) a m {p} (by simpa) bad (by simpa using (hb p hp).2)
    (by simpa using hcard)
  simp only [mem_singleton, forall_eq, prod_singleton, card_singleton, pow_one, abs_le] at hc
  have hfrac : ((bad p).card : ℝ) / p ≤ k / z :=
    div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) hz hzp
  have hk : (k : ℝ) ≤ k * m / z := (le_div_iff₀ hz).mpr
    (mul_le_mul_of_nonneg_left hzm (Nat.cast_nonneg _))
  calc
    _ ≤ k + m * (((bad p).card : ℝ) / p) := sub_le_iff_le_add.mp hc.2
    _ ≤ k * m / z + m * (k / z) := add_le_add hk
      (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _))
    _ = _ := by ring

/-- Under a complete cover, each small-prime survivor is hit by a large prime. -/
theorem large_prime_loss (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (N : ℕ) (hN : P.card ≤ N)
    (a : ℤ) (m : ℕ) (z : ℝ) (hz : 0 < z) (hzm : z ≤ m) (bad : ℕ → Finset ℤ)
    (hb : Classes k bad)
    (hcov : ∀ n : ℤ, a ≤ n → n < a + m → ∃ p ∈ P, n % (p : ℤ) ∈ bad p) :
    ((intervalSurvivors a m z bad).card : ℝ) ≤ N * (2 * k * m / z) := by
  let Q := P.filter fun p : ℕ => z ≤ (p : ℝ)
  let hits := fun p : ℕ => {n ∈ Ico a (a + m) | n % (p : ℤ) ∈ bad p}
  have hsub : intervalSurvivors a m z bad ⊆ Q.biUnion hits := by
    intro n hn
    obtain ⟨hi, hav⟩ := mem_filter.mp hn
    obtain ⟨p, hP, hb'⟩ := hcov n (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    have hz' : z ≤ p := by
      by_contra! hlt
      exact hav p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt), hp p hP⟩) hb'
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hP, hz'⟩, mem_filter.mpr ⟨hi, hb'⟩⟩
  calc
    _ ≤ (↑(∑ p ∈ Q, (hits p).card) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _p ∈ Q, (2 : ℝ) * k * m / z := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun p hq => ?_
      obtain ⟨hP, hz'⟩ := mem_filter.mp hq
      exact single_large_prime a m p (hp p hP) z hz hzm hz' bad hb
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((card_le_card (filter_subset _ _)).trans hN)) (by positivity)

end LargeSieve.Coverage
