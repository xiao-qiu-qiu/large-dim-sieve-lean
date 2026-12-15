import Statement

/-! A power lower bound for the sieve product, uniform in the local densities. -/

namespace LargeSieve.Coverage
open Finset Real

theorem product_lower {k : ℕ} (hk : 1 ≤ k) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 2 ≤ z → ∀ g : ℕ → ℝ, UpperDim k B z g →
      c * z ^ (-ε) ≤ V (primes z) g := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let t := ε / k
  have ht : 0 < t := div_pos hε hk0
  have hl : 0 < log 2 := log_pos (by norm_num)
  let C := (1 / t / log 2) ^ (k : ℝ) * (1 + B / log 2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro z hz g hg
  have hz0 : 0 < z := by linarith
  have hb : band z 2 = primes z := by
    refine filter_true_of_mem fun p hp => ?_
    have hprime : p.Prime := (mem_filter.mp hp).2
    exact_mod_cast hprime.two_le
  have hu := hg.2 2 z le_rfl hz le_rfl
  rw [hb] at hu
  have hV : 0 < V (primes z) g := prod_pos fun p hp => sub_pos.mpr (hg.1 p hp).2
  rw [rpow_neg hz0.le, ← mul_inv, inv_le_comm₀ (mul_pos hC (rpow_pos_of_pos hz0 ε)) hV]
  refine hu.trans ?_
  have hlog : log z / log 2 ≤ 1 / t / log 2 * z ^ t := by
    refine (div_le_div_of_nonneg_right (log_le_rpow_div hz0.le ht) hl.le).trans ?_
    exact le_of_eq (by ring)
  have hpow := rpow_le_rpow (div_nonneg (log_nonneg (by linarith)) hl.le) hlog hk0.le
  refine (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 1 + B / log 2)).trans ?_
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hz0.le,
    show t * k = ε from div_mul_cancel₀ _ hk0.ne']
  unfold C
  exact le_of_eq (by ring)

end LargeSieve.Coverage
