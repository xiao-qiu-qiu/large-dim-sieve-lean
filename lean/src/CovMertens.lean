import Statement
import Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens

/-! Mertens' estimate on a half-open band and its quadratic Euler-product error. -/

namespace LargeSieve.Coverage
open Finset Real ErdosStraus.PrimeEstimates.Mertens WeightedTorusJets.Mertens
noncomputable section

private lemma endpoint {w y : ℝ} (hw : 2 ≤ w) (hwy : w ≤ y) :
    (∑ p ∈ band y w, 1 / (p : ℝ)) + primeReciprocalSum ⌊w⌋₊ ≤
      primeReciprocalSum ⌊y⌋₊ + 1 / log w := by
  have hw0 : 0 < w := by linarith
  have hunion : band y w ∪ primesUpTo ⌊w⌋₊ ⊆ primesUpTo ⌊y⌋₊ := by
    intro p hp
    rw [mem_primesUpTo]
    rcases mem_union.mp hp with hb | hb
    · obtain ⟨hp', _⟩ := mem_filter.mp hb
      exact ⟨(mem_filter.mp hp').2,
        Nat.le_floor (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp').1)).le⟩
    · obtain ⟨hprime, hle⟩ := mem_primesUpTo.mp hb
      exact ⟨hprime, hle.trans (Nat.floor_mono hwy)⟩
  have heq (p : ℕ) (hp : p ∈ band y w ∩ primesUpTo ⌊w⌋₊) : (p : ℝ) = w := by
    obtain ⟨hb, hp'⟩ := mem_inter.mp hp
    exact le_antisymm ((Nat.cast_le.mpr (mem_primesUpTo.mp hp').2).trans
      (Nat.floor_le hw0.le)) (mem_filter.mp hb).2
  have hsub : band y w ∩ primesUpTo ⌊w⌋₊ ⊆ {⌊w⌋₊} := by
    intro p hp
    rw [mem_singleton, ← heq p hp, Nat.floor_natCast]
  unfold primeReciprocalSum
  rw [← sum_union_inter]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg hunion (by intros; positivity)) ?_
  calc
    _ ≤ ∑ _p ∈ band y w ∩ primesUpTo ⌊w⌋₊, 1 / log w := by
      refine sum_le_sum fun p hp => ?_
      rw [heq p hp]
      exact one_div_le_one_div_of_le (log_pos (by linarith))
        ((log_le_sub_one_of_pos hw0).trans (by linarith))
    _ ≤ ∑ _p ∈ ({⌊w⌋₊} : Finset ℕ), 1 / log w :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => one_div_nonneg.mpr
        (log_nonneg (by linarith)))
    _ = _ := sum_singleton _ _

/-- The upstream `mertensSecond` applies partial summation to the bounded first moment. -/
theorem band_reciprocal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w y : ℝ, 2 ≤ w → w ≤ y →
      (∑ p ∈ band y w, 1 / (p : ℝ)) ≤ log (log y / log w) + C / log w := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  refine ⟨2 * C + 1, by positivity, fun w y hw hwy => ?_⟩
  have hw0 : 0 < w := by linarith
  have hlw : 0 < log w := log_pos (by linarith)
  have hly := log_le_log hw0 hwy
  rw [log_div (hlw.trans_le hly).ne' hlw.ne', add_div, mul_div_assoc]
  linarith only [endpoint hw hwy, (abs_le.mp (hM w hw)).1,
    (abs_le.mp (hM y (hw.trans hwy))).2, div_le_div_of_nonneg_left hC.le hlw hly]

theorem band_quadratic {w y : ℝ} (hw : 2 ≤ w) :
    (∑ p ∈ band y w, (1 / (p : ℝ)) ^ 2) ≤ E₁ / log w := by
  have hw0 : 0 < w := by linarith
  rw [le_div_iff₀ (log_pos (by linarith)), sum_mul]
  refine le_trans (sum_le_sum ?_)
    (E₁.summable.sum_le_tsum (band y w) fun p _ => E₁.summand_nonneg p)
  intro p hp
  obtain ⟨hprime, hwp⟩ := mem_filter.mp hp
  rw [ite_eq_left (mem_filter.mp hprime).2, one_div, inv_pow, inv_mul_eq_div]
  have hp0 := hw0.trans_le hwp
  exact div_le_div₀ (log_nonneg (by linarith)) (log_le_log hw0 hwp)
    (mul_pos hp0 (by linarith)) (by nlinarith)

end
end LargeSieve.Coverage
