import CovDimension
import CovLower
import CovLoss

/-! §6. Transfer the lower sieve to a uniform bound for covered intervals. -/

namespace LargeSieve
open Finset Real

namespace Coverage

private theorem exponent_margin {s u : ℝ} (hs : 1 < s) (hu : s < u) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 + 2 * δ ≤ u ∧
      δ + (1 + 2 * δ) * s * (1 + δ) ≤ u + -δ := by
  let δ := min (1/2) ((u - s) / (4 * s + 2))
  have hs0 : 0 < s := by linarith
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hu) (by positivity))
  have hle : δ ≤ 1/2 := min_le_left _ _
  have hgap : δ * (4 * s + 2) ≤ u - s :=
    (le_div_iff₀ (by positivity : 0 < 4 * s + 2)).mp (min_le_right _ _)
  have hprod : (1 + 2 * δ) * (1 + δ) ≤ 1 + 4 * δ := by
    linarith only [mul_le_mul_of_nonneg_right hle hδ.le]
  exact ⟨δ, hδ, hle, by linarith only [hs, hgap, mul_pos hs0 hδ],
    by linarith only [hgap, mul_le_mul_of_nonneg_left hprod hs0.le]⟩

private theorem absorb_budget {x C η c M V₀ s u δ : ℝ} (hx : 1 ≤ x) (hC : 0 < C)
    (hη : 0 < η) (hc : 0 < c) (hM : x ^ u ≤ M)
    (hV : c * x ^ (-δ) ≤ V₀) (hδ : 0 < δ)
    (hmargin : δ + (1 + 2 * δ) * s * (1 + δ) ≤ u + -δ)
    (hlarge : (C / (η * c)) ^ δ⁻¹ ≤ x) :
    C * ((x ^ (1 + 2 * δ)) ^ s) ^ (1 + δ) ≤ η * (M * V₀) := by
  have hx0 := zero_lt_one.trans_le hx
  have hpow := rpow_le_rpow (by positivity) hlarge hδ.le
  rw [rpow_inv_rpow (by positivity) hδ.ne', div_le_iff₀ (by positivity)] at hpow
  let r := (1 + 2 * δ) * s * (1 + δ)
  rw [← rpow_mul hx0.le, ← rpow_mul hx0.le]
  calc
    C * x ^ r ≤ (x ^ δ * (η * c)) * x ^ r :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = η * c * x ^ (δ + r) := by rw [rpow_add hx0]; ring
    _ ≤ η * c * x ^ (u + -δ) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx hmargin) (by positivity)
    _ = η * (x ^ u * (c * x ^ (-δ))) := by rw [rpow_add hx0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hM hV (by positivity)
      ((by positivity : 0 ≤ x ^ u).trans hM)) hη.le

/-- Sieve all primes below `x^(1+2δ)` on the original interval. -/
private theorem small_lower {k : ℕ} {s ρ : ℝ} (hk : 1 ≤ k) (hs : 1 < s) (hρ : 0 < ρ)
    (hl : ∀ B : ℝ, 0 ≤ B → Lower R₁ k B s ρ) {u : ℝ} (hu : s < u) :
    ∃ δ A K : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ u ∧ 0 < A ∧
      ∀ x : ℝ, 1 ≤ x → K ≤ x → ∀ (a : ℤ) (m : ℕ), x ^ u ≤ m →
        ∀ bad : ℕ → Finset ℤ, Classes k bad →
          A * m / x ^ δ ≤ ((intervalSurvivors a m (x ^ (1 + 2 * δ)) bad).card : ℝ) := by
  obtain ⟨δ, hδ, hle, hδu, hmargin⟩ := exponent_margin hs hu
  obtain ⟨B, hB, hdim⟩ := classes_upper_dim k
  obtain ⟨Z, η, hη, sieve⟩ := hl B hB
  obtain ⟨C, hC, budget⟩ := interval_budget hk δ hδ
  obtain ⟨c, hc, hv⟩ := product_lower hk hB (show 0 < δ / 2 by positivity)
  let K := max (max 2 Z) ((C / (η * c)) ^ δ⁻¹)
  refine ⟨δ, ρ * c, K, hδ, hδu, by positivity, ?_⟩
  intro x hx hK a m hm bad hb
  let z := x ^ (1 + 2 * δ)
  have hx0 := zero_lt_one.trans_le hx
  have hxz : x ≤ z := self_le_rpow_of_one_le hx (by linarith)
  have hmax : max 2 Z ≤ z := (le_max_left _ _).trans (hK.trans hxz)
  have hz := (le_max_left _ _).trans hmax
  have hZ := (le_max_right _ _).trans hmax
  have hY : 1 ≤ z ^ s := one_le_rpow (hx.trans hxz) (by linarith)
  have hm0 : (0 : ℝ) < m := (rpow_pos_of_pos hx0 u).trans_le hm
  have hg := hdim bad hb z
  have hV : c * x ^ (-δ) ≤ V (primes z) (localDensity bad) := by
    refine le_trans ?_ (hv z hz _ hg)
    unfold z
    rw [← rpow_mul hx0.le]
    refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx ?_) hc.le
    linarith only [mul_le_mul_of_nonneg_right hle hδ.le]
  have hrem := (budget z _ hY a m bad hb).trans
    (absorb_budget hx hC hη hc hm hV hδ hmargin ((le_max_right _ _).trans hK))
  have h := sieve z hZ _ hg ℤ (Ico a (a + m)) (fun _ => 1)
    (intervalHits z bad) m (fun _ _ => zero_le_one) hm0 hrem
  rw [interval_survivors_eq] at h
  apply le_trans _ h
  calc
    _ = ρ * ((m : ℝ) * (c * x ^ (-δ))) := by rw [rpow_neg hx0.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hm0.le) hρ.le

private theorem loss_strict (k : ℕ) {A x M δ : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hM : 0 < M) (hδ : 0 < δ) (hlarge : ((2 * k + 1) / A) ^ δ⁻¹ ≤ x) :
    x * (2 * k * M / x ^ (1 + 2 * δ)) < A * M / x ^ δ := by
  let t := x ^ δ
  have ht : 0 < t := rpow_pos_of_pos hx δ
  have hlt : 2 * k < A * t := by
    have hpow := rpow_le_rpow (by positivity) hlarge hδ.le
    rw [rpow_inv_rpow (by positivity) hδ.ne'] at hpow
    have h : 2 * k + 1 ≤ t * A := (div_le_iff₀ hA).mp hpow
    linarith
  have hz : x ^ (1 + 2 * δ) = x * (t * t) := by
    rw [two_mul, rpow_add hx, rpow_one, rpow_add hx]
  rw [hz]
  change x * (2 * k * M / (x * (t * t))) < A * M / t
  field_simp
  linarith only [hlt]

end Coverage

open Coverage

/-- §6. Any strict loss in the exponent absorbs the interval remainder and
the large-prime contribution, uniformly in the translate and the residue classes. -/
theorem cover_of_lower {k : ℕ} {s ρ : ℝ} (hk : 1 ≤ k) (hs : 1 < s) (hρ : 0 < ρ)
    (hl : ∀ B : ℝ, 0 ≤ B → Lower R₁ k B s ρ) {u : ℝ} (hu : s < u) : CoverBound k u := by
  obtain ⟨δ, A, K, hδ, hδu, hA, hsmall⟩ := small_lower hk hs hρ hl hu
  let R := max (max 1 K) (((2 * k + 1) / A) ^ δ⁻¹)
  have hR : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨R ^ u, ?_⟩
  intro N hN P hp hP bad hb a m hcov
  let x := R * N
  have hNx : (N : ℝ) ≤ x := le_mul_of_one_le_left (Nat.cast_nonneg _) hR
  have hRx : R ≤ x := le_mul_of_one_le_right (zero_le_one.trans hR) (by exact_mod_cast hN)
  have hx := hR.trans hRx
  have hx0 := zero_lt_one.trans_le hx
  have hK : K ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hRx)
  rw [← mul_rpow (zero_le_one.trans hR) (Nat.cast_nonneg _)]
  by_contra! hm
  let z := x ^ (1 + 2 * δ)
  have hz : 0 < z := rpow_pos_of_pos hx0 _
  have hzm : z ≤ m := (rpow_le_rpow_of_exponent_le hx hδu).trans hm.le
  obtain ⟨reps, hr, hsub⟩ := Coverage.normalize P bad hb
  have hcovered : ∀ n : ℤ, a ≤ n → n < a + m → ∃ p ∈ P, n % (p : ℤ) ∈ reps p := by
    intro n hlo hhi
    obtain ⟨p, hmem, b, hb', heq⟩ := hcov n hlo hhi
    exact ⟨p, hmem, heq.eq.symm ▸ hsub p hmem b hb'⟩
  have hupper := large_prime_loss P hp N hP a m z hz hzm reps hr hcovered
  have hlower := hsmall x hx hK a m hm.le reps hr
  have hstrict := loss_strict k hA hx0 (hz.trans_le hzm) hδ ((le_max_right _ _).trans hRx)
  exact hstrict.not_ge (hlower.trans (hupper.trans
    (mul_le_mul_of_nonneg_right hNx (by positivity))))

end LargeSieve
