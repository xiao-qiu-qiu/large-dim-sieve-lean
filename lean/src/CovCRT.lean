import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interval counts for simultaneous forbidden residue classes. -/

open Finset

namespace LargeSieve.Coverage

private theorem one_class (a : ℤ) (m q : ℕ) (hq : 0 < q) (v : ℤ) :
    |(#{n ∈ Ico a (a + m) | n ≡ v [ZMOD (q : ℤ)]} : ℝ) - (m : ℝ) / q| ≤ 1 := by
  let x := ((a : ℚ) - v) / q
  let y := (((a + (m : ℤ) : ℤ) : ℚ) - v) / q
  have heq : y = x + (m : ℚ) / q := by
    dsimp [x, y]
    push_cast
    ring
  have hx : x ≤ y := by
    rw [heq]
    exact le_add_of_nonneg_right (div_nonneg (by exact_mod_cast m.zero_le) (by exact_mod_cast hq.le))
  have hcard : (#{n ∈ Ico a (a + m) | n ≡ v [ZMOD (q : ℤ)]} : ℤ) = ⌈y⌉ - ⌈x⌉ := by
    rw [Int.Ico_filter_modEq_card _ _ (Int.natCast_pos.mpr hq), Int.cast_natCast]
    exact max_eq_left (sub_nonneg.mpr (Int.ceil_mono hx))
  have hb : |(↑(⌈y⌉ - ⌈x⌉) : ℚ) - (m : ℚ) / q| ≤ 1 := by
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [Int.le_ceil x, Int.le_ceil y, Int.ceil_lt_add_one x,
      Int.ceil_lt_add_one y]
  rw [← hcard] at hb
  have hcast := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hcast
  exact hcast

private theorem modEq_product (d : Finset ℕ) (hd : ∀ p ∈ d, p.Prime) (n v : ℤ) :
    (∀ p ∈ d, n ≡ v [ZMOD (p : ℤ)]) ↔ n ≡ v [ZMOD ((∏ p ∈ d, p : ℕ) : ℤ)] := by
  induction d using Finset.induction_on with
  | empty => simp [Int.modEq_iff_dvd]
  | @insert p s hp ih =>
    rw [Finset.forall_mem_insert] at hd ⊢
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hd.1 (hd.2 q hq)).mpr (by rintro rfl; contradiction)
    rw [ih hd.2, prod_insert hp, Nat.cast_mul]
    exact Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)

private theorem residue_fiber (d : Finset ℕ) (hd : ∀ p ∈ d, p.Prime)
    (f : d → ℤ) (hf : ∀ p : d, 0 ≤ f p ∧ f p < (p.val : ℤ)) :
    ∃ v : ℤ, ∀ n : ℤ, (fun p : d => n % (p.val : ℤ)) = f ↔
      n ≡ v [ZMOD ((∏ p ∈ d, p : ℕ) : ℤ)] := by
  obtain ⟨v, hv⟩ := Nat.chineseRemainderOfFinset (fun p : d => (f p).toNat)
    (fun p => p.val) univ (fun p _ => (hd _ p.property).ne_zero)
    (fun p _ q _ hpq => (Nat.coprime_primes (hd _ p.property) (hd _ q.property)).mpr
      (fun h => hpq (Subtype.ext h)))
  have hv' (p : d) : (v : ℤ) % (p.val : ℤ) = f p := by
    have he : (v : ℤ) ≡ ((f p).toNat : ℤ) [ZMOD (p.val : ℤ)] := by
      exact_mod_cast hv p (mem_univ p)
    rw [Int.toNat_of_nonneg (hf p).1, Int.ModEq, Int.emod_eq_of_lt (hf p).1 (hf p).2] at he
    exact he
  refine ⟨v, fun n => ?_⟩
  rw [← modEq_product d hd, funext_iff]
  constructor
  · intro h p hp
    exact (h ⟨p, hp⟩).trans (hv' ⟨p, hp⟩).symm
  · intro h p
    exact (h p p.property).eq.trans (hv' p)

/-- Each tuple of permitted representatives contributes at most one unit of error. -/
theorem crt_count_product (a : ℤ) (m : ℕ) (d : Finset ℕ) (hd : ∀ p ∈ d, p.Prime)
    (bad : ℕ → Finset ℤ) (hnorm : ∀ p ∈ d, ∀ b ∈ bad p, 0 ≤ b ∧ b < (p : ℤ)) :
    |(#{n ∈ Ico a (a + m) | ∀ p ∈ d, n % (p : ℤ) ∈ bad p} : ℝ) -
      (m : ℝ) * ∏ p ∈ d, ((bad p).card : ℝ) / p| ≤ ∏ p ∈ d, ((bad p).card : ℝ) := by
  classical
  let D := ∏ p ∈ d, p
  have hD : 0 < D := Finset.prod_pos fun p hp => (hd _ hp).pos
  let T : Finset (d → ℤ) := Fintype.piFinset fun p => bad p.val
  let g := fun (n : ℤ) (p : d) => n % (p.val : ℤ)
  let I := Ico a (a + (m : ℤ))
  have hT : (T.card : ℝ) = ∏ p ∈ d, ((bad p).card : ℝ) := by
    dsimp [T]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_coe_sort d (fun p => ((bad p).card : ℝ))
  have hcount : #{n ∈ I | ∀ p ∈ d, n % (p : ℤ) ∈ bad p} =
      ∑ f ∈ T, #{n ∈ I | g n = f} := by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext n
    simp [g, T]
  have hmain : (m : ℝ) * (∏ p ∈ d, ((bad p).card : ℝ) / p) = ∑ _f ∈ T, (m : ℝ) / D := by
    rw [sum_const, nsmul_eq_mul, hT, prod_div_distrib]
    dsimp [D]
    rw [Nat.cast_prod]
    ring
  rw [hcount, Nat.cast_sum, hmain, ← sum_sub_distrib, ← hT]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _f ∈ T, (1 : ℝ) := by
      refine sum_le_sum fun f hf => ?_
      obtain ⟨v, hv⟩ := residue_fiber d hd f fun p =>
        hnorm p p.property _ (Fintype.mem_piFinset.mp hf p)
      have hfiber : {n ∈ I | g n = f} = {n ∈ I | n ≡ v [ZMOD (D : ℤ)]} :=
        Finset.filter_congr fun n _ => hv n
      rw [hfiber]
      exact one_class a m D hD v
    _ = _ := by simp

/-- With at most `k` classes per prime, the error is at most `k^#d`. -/
theorem crt_count {k : ℕ} (a : ℤ) (m : ℕ) (d : Finset ℕ) (hd : ∀ p ∈ d, p.Prime)
    (bad : ℕ → Finset ℤ) (hnorm : ∀ p ∈ d, ∀ b ∈ bad p, 0 ≤ b ∧ b < (p : ℤ))
    (hcard : ∀ p ∈ d, (bad p).card ≤ k) :
    |(#{n ∈ Ico a (a + m) | ∀ p ∈ d, n % (p : ℤ) ∈ bad p} : ℝ) -
      (m : ℝ) * ∏ p ∈ d, ((bad p).card : ℝ) / p| ≤ (k : ℝ) ^ d.card := by
  refine (crt_count_product a m d hd bad hnorm).trans ?_
  have h : (∏ p ∈ d, (bad p).card) ≤ ∏ _p ∈ d, k :=
    Finset.prod_le_prod hcard
  rw [prod_const] at h
  exact_mod_cast h

end LargeSieve.Coverage
