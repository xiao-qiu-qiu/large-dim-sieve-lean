import CovInterval
import CovMertens

/-! Uniform upper dimension for any family of at most `min (p-1) k` classes. -/

namespace LargeSieve.Coverage
open Finset Real WeightedTorusJets.Mertens
noncomputable section

variable {k : ℕ} {bad : ℕ → Finset ℤ}

private theorem local_bounds (hb : Classes k bad) {p : ℕ} (hp : p.Prime) :
    0 ≤ localDensity bad p ∧ localDensity bad p < 1 ∧
    localDensity bad p ≤ k * (1 / (p : ℝ)) ∧
    (1 - localDensity bad p)⁻¹ ≤ (k : ℝ) + 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hc := (hb p hp).1
  have hk : ((bad p).card : ℝ) ≤ k := by exact_mod_cast hc.trans (min_le_right _ _)
  have hsub : ((bad p).card : ℝ) + 1 ≤ p := by
    have := hp.one_le
    exact_mod_cast (show (bad p).card + 1 ≤ p by omega)
  have hlt : localDensity bad p < 1 := (div_lt_one hp0).mpr (by linarith)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp0.le, hlt, ?_, ?_⟩
  · rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right hk hp0.le
  · rw [← one_div, div_le_iff₀ (sub_pos.mpr hlt)]
    unfold localDensity
    field_simp
    linarith only [hk, mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k)]

private theorem local_log (hb : Classes k bad) {p : ℕ} (hp : p.Prime) :
    -log (1 - localDensity bad p) ≤
      k * (1 / (p : ℝ)) + ((k : ℝ) + 1) * k ^ 2 * (1 / (p : ℝ)) ^ 2 := by
  obtain ⟨hg, hlt, hmain, hinv⟩ := local_bounds hb hp
  let t := localDensity bad p
  have ht : 0 < 1 - t := sub_pos.mpr hlt
  calc
    -log (1 - t) ≤ (1 - t)⁻¹ - 1 := by linarith [one_sub_inv_le_log_of_pos ht]
    _ = t + (1 - t)⁻¹ * t ^ 2 := by field_simp; ring
    _ ≤ k * (1 / (p : ℝ)) + ((k : ℝ) + 1) * (k * (1 / (p : ℝ))) ^ 2 :=
      add_le_add hmain (mul_le_mul hinv (pow_le_pow_left₀ hg hmain 2)
        (sq_nonneg _) (by positivity))
    _ = _ := by ring

private theorem log_product (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ bad : ℕ → Finset ℤ, Classes k bad → ∀ w y : ℝ, 2 ≤ w → w ≤ y →
      log ((V (band y w) (localDensity bad))⁻¹) ≤
        k * log (log y / log w) + D / log w := by
  obtain ⟨C, hC, hrec⟩ := band_reciprocal
  let A := ((k : ℝ) + 1) * (k : ℝ) ^ 2
  have hA : 0 ≤ A := by unfold A; positivity
  have hE := E₁.nonneg
  refine ⟨k * C + A * E₁, by positivity, fun bad hb w y hw hwy => ?_⟩
  have hp (p : ℕ) (h : p ∈ band y w) : p.Prime := (mem_filter.mp (mem_filter.mp h).1).2
  unfold V
  rw [log_inv, log_prod (fun p h => (sub_pos.mpr (local_bounds hb (hp p h)).2.1).ne'),
    ← sum_neg_distrib]
  refine (sum_le_sum (fun p h => local_log hb (hp p h))).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hrec w y hw hwy) (Nat.cast_nonneg k))
    (mul_le_mul_of_nonneg_left (band_quadratic (y := y) hw) hA)).trans ?_
  exact le_of_eq (by ring)

private lemma exp_error {D w : ℝ} (hD : 0 ≤ D) (hw : 2 ≤ w) :
    exp (D / log w) ≤ 1 + (exp (D / log 2) * D) / log w := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlw := log_le_log (by norm_num : (0 : ℝ) < 2) hw
  let t := D / log w
  have ht : 0 ≤ t := div_nonneg hD (hl2.le.trans hlw)
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  have hb := mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (div_le_div_of_nonneg_left hD hl2 hlw)) ht
  rw [mul_div_assoc]
  change exp t ≤ 1 + exp (D / log 2) * t
  linarith only [h, hb]

theorem classes_upper_dim (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ bad : ℕ → Finset ℤ, Classes k bad →
      ∀ z : ℝ, UpperDim k B z (localDensity bad) := by
  obtain ⟨D, hD, hprod⟩ := log_product k
  refine ⟨exp (D / log 2) * D, by positivity, fun bad hb z => ⟨?_, ?_⟩⟩
  · intro p hp
    obtain ⟨h0, h1, _⟩ := local_bounds hb (mem_filter.mp hp).2
    exact ⟨h0, h1⟩
  intro w y hw hwy _
  have hV : 0 < V (band y w) (localDensity bad) :=
    prod_pos fun _ hp => sub_pos.mpr (local_bounds hb (mem_filter.mp (mem_filter.mp hp).1).2).2.1
  have hratio : 0 < log y / log w :=
    div_pos (log_pos (by linarith)) (log_pos (by linarith))
  have h := exp_le_exp.mpr (hprod bad hb w y hw hwy)
  rw [exp_log (inv_pos.mpr hV), exp_add, mul_comm (k : ℝ), ← rpow_def_of_pos hratio] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_error hD hw) (by positivity))

end
end LargeSieve.Coverage
