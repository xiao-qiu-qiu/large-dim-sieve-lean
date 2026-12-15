import PreSieve
import PreRestrict

namespace LargeSieve.Pre
open Finset Real
noncomputable section

variable {Ω : Type} {κ B z s : ℝ} {g : ℕ → ℝ} {t m : ℕ}
  {a : Finset Ω} {w : Ω → ℝ} {hits : Ω → Factors} {X : ℝ}

/-- Sieve the small primes on a fixed large-prime intersection. -/
private theorem local_error (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hg : UpperDim κ B z g)
    (ht : 0 < (t : ℝ)) (hT : 2 * cap κ B * cap κ B ≤ (t : ℝ))
    {y : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) (hw : ∀ x ∈ a, 0 ≤ w x) (hX : 0 ≤ X)
    (m : ℕ) {d : Factors} (hd : d ⊆ band z y) :
    |residual (sift a hits (primes y)) w hits g (X * V (primes y) g) d| ≤
      X * V (primes y) g * loss (cap κ B) t m * density g d +
      ∑ e ∈ closedModuli (primes y) (cost y m), |residual a w hits g X (d ∪ e)| := by
  have hd' : d ⊆ primes z := hd.trans (filter_subset _ _)
  have h := presieve (hits := hits) hκ hB hg ht hT hy hyz
    (a := fibre a hits d) (fun x hx => hw x (mem_filter.mp hx).1)
    (mul_nonneg hX (den_nonneg hg.1 hd')) m
  rw [residual, sift_mass, mul_right_comm X]
  refine h.trans_eq (congrArg₂ (· + ·) (by ring) ?_)
  refine sum_congr rfl fun e he => ?_
  rw [fibre_residual _ _ _ _ _ ((band_disj y z).mono hd (mem_closed.mp he).1)]

theorem transfer (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hg : UpperDim κ B z g)
    (ht : 0 < (t : ℝ)) (hT : 2 * cap κ B * cap κ B ≤ (t : ℝ))
    {y L : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) (hL : log z = L * log y)
    (hc : cost y m ≤ z ^ (1 / κ)) {N : ℕ} (hN : s * L ≤ N)
    (hw : ∀ x ∈ a, 0 ≤ w x) (hX : 0 ≤ X) :
    remainder (moduli (primes z) (z ^ s))
        (residual (sift a hits (primes y)) w hits (cut (primes y) g) (X * V (primes y) g)) ≤
      X * V (primes y) g * loss (cap κ B) t m * (V (band z y) g)⁻¹ ^ 4 +
      4 ^ N * R₁ (moduli (primes z) (z ^ (s + 1 / κ))) (residual a w hits g X) := by
  let P := primes y
  let Q := band z y
  let D := moduli Q (z ^ s)
  let E := closedModuli P (cost y m)
  let F := moduli (primes z) (z ^ (s + 1 / κ))
  let r := residual a w hits g X
  let r' := residual (sift a hits P) w hits g (X * V P g)
  let A := X * V P g * loss (cap κ B) t m
  have hP : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1 := fun p hp => hg.1 p (primes_mono hyz hp)
  have hQ : ∀ p ∈ Q, 0 ≤ g p ∧ g p < 1 := fun p hp => hg.1 p (mem_filter.mp hp).1
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hX (V_pos hP).le) (loss_nonneg (cap_pos hB).le t m)
  have hz := zero_lt_two.trans_le (hy.trans hyz)
  have hD : ∀ d ∈ D, d ⊆ Q := fun _ hd => (mem_mod.mp hd).1
  have hE : ∀ e ∈ E, e ⊆ P := fun _ he => (mem_closed.mp he).1
  have hsum : (∑ d ∈ D, ∑ e ∈ E, |r (d ∪ e)|) ≤ R₁ F r :=
    sum_unions (band_disj y z) hD hE (fun _ hd _ he => join_modulus hyz hz hc hd he) r
  have hmodel : (∑ d ∈ D, (4 : ℝ) ^ d.card * density g d) ≤ (V Q g)⁻¹ ^ 4 := by
    simpa using moment hQ 4 hD
  have hpoint (d : Factors) (hd : d ∈ D) :
      (4 : ℝ) ^ d.card * |r' d| ≤ A * (4 ^ d.card * density g d) +
        4 ^ N * ∑ e ∈ E, |r (d ∪ e)| := by
    have h := local_error (hits := hits) hκ hB hg ht hT (one_le_two.trans hy)
      hyz hw hX m (hD d hd)
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) d.card)).trans ?_
    rw [mul_add, mul_left_comm (4 ^ d.card : ℝ) A]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (count_bound hy hL hz hN hd))
      (sum_nonneg fun _ _ => abs_nonneg _))
  rw [cut_remainder]
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hmodel hA)
    (mul_le_mul_of_nonneg_left hsum (pow_nonneg (by norm_num) _))

/-- The additional fifth inverse factor changes the scale from `XV_s` to `XV`. -/
theorem normalize {A U M δ e : ℝ} (hA : 0 ≤ A) (hU : 0 < U) (hM : U⁻¹ ≤ M)
    (he : 0 ≤ e) (hδ : e * M ^ 5 ≤ δ) :
    A * e * U⁻¹ ^ 4 ≤ δ * (A * U) := by
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr hU).le hM 5) he).trans hδ
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (mul_nonneg hA hU.le))
  rw [pow_succ _ 4]
  calc
    _ = A * e * U⁻¹ ^ 4 * (U⁻¹ * U) := by rw [inv_mul_cancel₀ hU.ne', mul_one]
    _ = _ := by ring

end
end LargeSieve.Pre
