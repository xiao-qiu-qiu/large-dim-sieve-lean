import PreSplit

namespace LargeSieve.Pre
open Finset Real
noncomputable section

variable {Ω : Type} {κ B z : ℝ} {g : ℕ → ℝ} {t : ℕ}
  {a : Finset Ω} {w : Ω → ℝ} {hits : Ω → Factors} {X : ℝ}

def Estimate (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (g : ℕ → ℝ)
    (X K y : ℝ) (t m : ℕ) : Prop :=
  |survivors a w hits (primes y) - X * V (primes y) g| ≤
    X * V (primes y) g * loss K t m +
      R₁ (closedModuli (primes y) (cost y m)) (residual a w hits g X)

private lemma initial {y K : ℝ} (hK : 0 ≤ K) (hy : 1 ≤ y) (h₂ : y ≤ 2) (hX : 0 ≤ X)
    (m : ℕ) : Estimate a w hits g X K y t m := by
  have hP : primes y = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hp =>
    (mem_prime.mp hp).2.not_ge (h₂.trans (prime_two hp))
  have hc : 1 ≤ cost y m := one_le_pow₀ hy
  have hD : closedModuli ∅ (cost y m) = {∅} := by
    ext d
    rw [mem_closed, mem_singleton]
    exact ⟨fun h => subset_empty.mp h.1, fun h => by subst d; simp [hc]⟩
  unfold Estimate
  rw [hP, hD]
  have h : |(∑ x ∈ a, w x) - X| ≤ X * loss K t m + |(∑ x ∈ a, w x) - X| :=
    le_add_of_nonneg_left (mul_nonneg hX (loss_nonneg hK t m))
  simpa [survivors, V, R₁, residual, intersectionMass, density] using h

private theorem extend {y : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hg : UpperDim κ B z g) (ht : 0 < (t : ℝ)) (hT : 2 * cap κ B * cap κ B ≤ (t : ℝ))
    (hy : 2 ≤ y) (hyz : y ≤ z) (hw : ∀ x ∈ a, 0 ≤ w x) (hX : 0 ≤ X) (m : ℕ)
    (ih : ∀ d ∈ limited (band y (√y)) m, Estimate (fibre a hits d) w hits g
      (X * density g d) (cap κ B) (√y) t (m + 1)) :
    Estimate a w hits g X (cap κ B) y t m := by
  let P := primes (√y)
  let Q := band y (√y)
  let D := limited Q m
  let E := closedModuli P (cost (√y) (m + 1))
  let F := closedModuli (primes y) (cost y m)
  let N := X * V P g
  have h₁ := one_le_two.trans hy
  have hxy := sqrt_le_self h₁
  have hP : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1 :=
    fun p hp => hg.1 p (primes_mono (hxy.trans hyz) hp)
  have hQ : ∀ p ∈ Q, 0 ≤ g p ∧ g p < 1 :=
    fun p hp => hg.1 p (primes_mono hyz (mem_filter.mp hp).1)
  have hN : 0 ≤ N := mul_nonneg hX (V_pos hP).le
  have hd : ∀ d ∈ D, d ⊆ Q := fun _ h => (mem_limited.mp h).1
  have he : ∀ e ∈ E, e ⊆ P := fun _ h => (mem_closed.mp h).1
  let r := residual a w hits g X
  have hr (d : Factors) (hdD : d ∈ D) :
      |intersectionMass (sift a hits P) w hits d - N * density g d| ≤
        N * loss (cap κ B) t (m + 1) * density g d + ∑ e ∈ E, |r (d ∪ e)| := by
    rw [sift_mass, show N * density g d = X * density g d * V P g by unfold N; ring]
    refine (ih d hdD).trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · change X * density g d * V P g * _ = _
      unfold N
      ring
    · refine sum_congr rfl fun e heE => ?_
      rw [fibre_residual _ _ _ _ _ ((band_disj _ _).mono (hd d hdD) (he e heE))]
  have hs := sum_le_sum hr
  rw [sum_add_distrib, ← mul_sum] at hs
  have hsum : (∑ d ∈ D, ∑ e ∈ E, |r (d ∪ e)|) ≤ R₁ F r :=
    sum_unions (band_disj _ _) hd he (fun _ hd _ he => band_cost h₁ hd he) r
  have hl := mul_le_mul_of_nonneg_left
    (loss_step m hQ (sqrt_band hκ hB hg hy hyz) ht hT) hN
  have hband := band_error (sift a hits P) w hits Q g N m
    (fun x hx => hw x (mem_filter.mp hx).1) hQ hN
  rw [sift_survivors, show P ∪ Q = primes y from (primes_split hxy).symm] at hband
  unfold Estimate
  rw [V_split hxy, ← mul_assoc]
  refine hband.trans ((add_le_add le_rfl (hs.trans (add_le_add le_rfl hsum))).trans ?_)
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  calc
    _ = N * (2 * elementary Q g m +
        loss (cap κ B) t (m + 1) * (∑ d ∈ D, density g d)) := by ring
    _ ≤ N * (loss (cap κ B) t m * V Q g) := hl
    _ = N * V Q g * loss (cap κ B) t m := by ring

/-- Pre-sieve all primes below `y`. Zero model mass is allowed since a large
modulus may have zero density. -/
theorem presieve (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hg : UpperDim κ B z g)
    (ht : 0 < (t : ℝ)) (hT : 2 * cap κ B * cap κ B ≤ (t : ℝ))
    {y : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z)
    (hw : ∀ x ∈ a, 0 ≤ w x) (hX : 0 ≤ X) (m : ℕ) :
    Estimate a w hits g X (cap κ B) y t m := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (log y / log 2) (one_lt_two : (1 : ℝ) < 2)
  have hlog := ((div_lt_iff₀ (log_pos one_lt_two)).mp hn).le
  clear hn
  induction n generalizing a X m y with
  | zero =>
    rw [pow_zero, one_mul] at hlog
    exact initial (cap_pos hB).le hy
      ((log_le_log_iff (zero_lt_one.trans_le hy) zero_lt_two).mp hlog) hX m
  | succ n ih =>
    rcases le_total y 2 with h | h
    · exact initial (cap_pos hB).le hy h hX m
    refine extend hκ hB hg ht hT h hyz hw hX m fun d hd => ?_
    have hd' : d ⊆ primes z := (mem_limited.mp hd).1.trans
      ((filter_subset _ _).trans (primes_mono hyz))
    have h₁ : 1 ≤ √y := by simpa using sqrt_le_sqrt hy
    refine ih h₁ ((sqrt_le_self hy).trans hyz) (fun x hx => hw x (mem_filter.mp hx).1)
      (mul_nonneg hX (den_nonneg hg.1 hd')) (m + 1) ?_
    rw [log_sqrt (zero_le_one.trans hy)]
    rw [pow_succ] at hlog
    linarith

end
end LargeSieve.Pre
