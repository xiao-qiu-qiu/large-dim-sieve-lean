import CovCRT
import Statement
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat

/-! The unweighted remainder on a translated integer interval. -/

open Finset

namespace LargeSieve.Coverage
noncomputable section

variable {k : ℕ}

/-- Each prime at least `k^(1/ε)` pays for its own factor of `k`. -/
private theorem pow_card_bound (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Finset ℕ, (∀ p ∈ d, p.Prime) →
      (k : ℝ) ^ d.card ≤ C * (∏ p ∈ d, (p : ℝ)) ^ ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let N := ⌈(k : ℝ) ^ ε⁻¹⌉₊
  refine ⟨(k : ℝ) ^ N, by positivity, ?_⟩
  intro d hd
  have hsmall : #{p ∈ d | p < N} ≤ N := by
    refine le_trans ?_ (card_range N).le
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  calc
    (k : ℝ) ^ d.card = ∏ _p ∈ d, (k : ℝ) := (prod_const _).symm
    _ ≤ ∏ p ∈ d, (if p < N then (k : ℝ) else 1) * (p : ℝ) ^ ε := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
      intro p hp
      split
      · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hd p hp).one_le
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hp' hε.le)
      · rename_i h
        have ht : (k : ℝ) ^ ε⁻¹ ≤ p :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt h))
        rw [one_mul]
        simpa only [Real.rpow_inv_rpow (Nat.cast_nonneg k) hε.ne'] using
          Real.rpow_le_rpow (by positivity) ht hε.le
    _ = (k : ℝ) ^ #{p ∈ d | p < N} * (∏ p ∈ d, (p : ℝ)) ^ ε := by
      rw [prod_mul_distrib, ← prod_filter, prod_const,
        Real.finsetProd_rpow d (fun p => (p : ℝ)) (fun _ _ => Nat.cast_nonneg _) ε]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk' hsmall)
      (Real.rpow_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) _)

/-- Distinct finite prime sets give distinct positive integers. -/
private theorem prime_family_card_le (Y : ℝ) (hY : 1 ≤ Y) (D : Finset (Finset ℕ))
    (hD : ∀ d ∈ D, ∀ p ∈ d, p.Prime)
    (hprod : ∀ d ∈ D, (∏ p ∈ d, (p : ℝ)) < Y) : (D.card : ℝ) ≤ Y := by
  let f := fun d : Finset ℕ => ∏ p ∈ d, p
  have hmap : Set.MapsTo f (D : Set (Finset ℕ)) (Ioc 0 ⌊Y⌋₊ : Finset ℕ) := by
    intro d hd
    refine mem_Ioc.mpr ⟨prod_pos fun p hp => (hD d hd p hp).pos, Nat.le_floor ?_⟩
    simpa only [f, Nat.cast_prod] using (hprod d hd).le
  have hinj : Set.InjOn f (D : Set (Finset ℕ)) := by
    intro d hd e he h
    exact (Nat.primeFactors_prod (hD d hd)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hD e he)))
  have hc := card_le_card_of_injOn f hmap hinj
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (zero_le_one.trans hY))

/-- The strict loss in the sieve level can absorb `Y^ε` in the total remainder. -/
private theorem sum_pow_card_bound (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ D : Finset (Finset ℕ),
      (∀ d ∈ D, ∀ p ∈ d, p.Prime) → (∀ d ∈ D, (∏ p ∈ d, (p : ℝ)) < Y) →
      (∑ d ∈ D, (k : ℝ) ^ d.card) ≤ C * Y ^ (1 + ε) := by
  obtain ⟨C, hC, hc⟩ := pow_card_bound hk ε hε
  refine ⟨C, hC, ?_⟩
  intro Y hY D hD hprod
  have hYpos := zero_lt_one.trans_le hY
  calc
    _ ≤ ∑ _d ∈ D, C * Y ^ ε := by
      refine sum_le_sum fun d hd => (hc d (hD d hd)).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (prod_nonneg fun _ _ => Nat.cast_nonneg _) (hprod d hd).le hε.le) hC.le
    _ = (D.card : ℝ) * (C * Y ^ ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Y * (C * Y ^ ε) := mul_le_mul_of_nonneg_right
      (prime_family_card_le Y hY D hD hprod) (by positivity)
    _ = _ := by rw [Real.rpow_add hYpos, Real.rpow_one, mul_left_comm]

def Classes (k : ℕ) (bad : ℕ → Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (bad p).card ≤ min (p - 1) k ∧
    ∀ b ∈ bad p, 0 ≤ b ∧ b < (p : ℤ)

def localDensity (bad : ℕ → Finset ℤ) (p : ℕ) : ℝ := ((bad p).card : ℝ) / p

def intervalHits (z : ℝ) (bad : ℕ → Finset ℤ) (n : ℤ) : Factors :=
  (primes z).filter fun p => n % (p : ℤ) ∈ bad p

def intervalSurvivors (a : ℤ) (m : ℕ) (z : ℝ) (bad : ℕ → Finset ℤ) : Finset ℤ :=
  {n ∈ Ico a (a + m) | ∀ p ∈ primes z, n % (p : ℤ) ∉ bad p}

theorem interval_survivors_eq (z : ℝ) (a : ℤ) (m : ℕ) (bad : ℕ → Finset ℤ) :
    survivors (Ico a (a + m)) (fun _ => 1) (intervalHits z bad) (primes z) =
      ((intervalSurvivors a m z bad).card : ℝ) := by
  classical
  have heq (n : ℤ) : Disjoint (primes z) (intervalHits z bad n) ↔
      ∀ p ∈ primes z, n % (p : ℤ) ∉ bad p := by
    rw [disjoint_left]
    exact ⟨fun h p hp hbad => h hp (mem_filter.mpr ⟨hp, hbad⟩),
      fun h p hp hhit => h p hp (mem_filter.mp hhit).2⟩
  unfold survivors
  simp_rw [heq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

theorem interval_budget (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z Y : ℝ), 1 ≤ Y → ∀ (a : ℤ) (m : ℕ) (bad : ℕ → Finset ℤ),
      Classes k bad →
      R₁ (moduli (primes z) Y) (fun d =>
        intersectionMass (Ico a (a + m)) (fun _ => 1) (intervalHits z bad) d -
          (m : ℝ) * density (localDensity bad) d) ≤ C * Y ^ (1 + δ) := by
  obtain ⟨C, hC, hc⟩ := sum_pow_card_bound hk δ hδ
  refine ⟨C, hC, ?_⟩
  intro z Y hY a m bad hb
  have hsub (d : Factors) (hd : d ∈ moduli (primes z) Y) : d ⊆ primes z :=
    mem_powerset.mp (mem_filter.mp hd).1
  have hp (d : Factors) (hd : d ∈ moduli (primes z) Y) (p : ℕ) (h : p ∈ d) : p.Prime :=
    (mem_filter.mp (hsub d hd h)).2
  refine le_trans (sum_le_sum ?_) (hc Y hY _ hp (fun _ hd => (mem_filter.mp hd).2))
  intro d hd
  have heq (n : ℤ) : d ⊆ intervalHits z bad n ↔ ∀ p ∈ d, n % (p : ℤ) ∈ bad p :=
    ⟨fun h _ hpd => (mem_filter.mp (h hpd)).2,
     fun h p hpd => mem_filter.mpr ⟨hsub d hd hpd, h p hpd⟩⟩
  unfold intersectionMass
  simp_rw [heq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact crt_count a m d (hp d hd) bad (fun p h => (hb p (hp d hd p h)).2)
    (fun p h => (hb p (hp d hd p h)).1.trans (min_le_right _ _))

end
end LargeSieve.Coverage
