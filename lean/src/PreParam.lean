import PreSplit

namespace LargeSieve.Pre
open Real
noncomputable section

private lemma geometric {A D t δ : ℝ} (hD : 0 < D) (ht : D ^ 5 < t) (hδ : 0 < δ) :
    ∃ m : ℕ, A * (D ^ m) ^ 5 / t ^ m ≤ δ := by
  have hd := pow_pos hD 5
  have ht' := hd.trans ht
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A / δ) ((one_lt_div hd).mpr ht)
  rw [div_pow, div_lt_div_iff₀ hδ (pow_pos hd m)] at hm
  refine ⟨m, (div_le_iff₀ (pow_pos ht' m)).mpr ?_⟩
  rw [← pow_mul, mul_comm m, pow_mul, mul_comm δ]
  exact hm.le

/-- Grow the reciprocal cutoff geometrically, and take one fixed moment
large enough for both the recursion and the final weighted error. -/
theorem parameters {κ B δ : ℝ} (hκ : 1 ≤ κ) (hδ : 0 < δ) :
    ∃ (t m : ℕ) (L : ℝ), 0 < (t : ℝ) ∧ 2 * cap κ B * cap κ B ≤ (t : ℝ) ∧
      1 ≤ L ∧ ((2 * m + 2 : ℕ) : ℝ) * κ ≤ L ∧
      loss (cap κ B) t m * (L ^ κ * dimFactor B) ^ 5 ≤ δ := by
  let K := cap κ B
  let D := (2 : ℝ) ^ κ
  let C := (2 * κ) ^ κ * dimFactor B
  have hD : 0 < D := rpow_pos_of_pos zero_lt_two _
  obtain ⟨t, ht⟩ := exists_nat_gt (max (2 * K * K) (D ^ 5))
  have htD := (le_max_right _ _).trans_lt ht
  obtain ⟨m, hm⟩ := geometric (A := 4 * K ^ t * K * C ^ 5) hD htD hδ
  have hκ₀ := zero_lt_one.trans_le hκ
  have h₂κ : 1 ≤ 2 * κ := by linarith
  refine ⟨t, m, 2 * κ * 2 ^ m, (pow_pos hD 5).trans htD, (le_max_left _ _).trans ht.le,
    one_le_mul_of_one_le_of_one_le h₂κ (one_le_pow₀ one_le_two), ?_, ?_⟩
  · have hp : 1 + (m : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa only [mul_one, one_add_one_eq_two] using
        one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) m
    push_cast
    calc
      _ = 2 * κ * (1 + (m : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (zero_le_one.trans h₂κ)
  · have he : (2 * κ * (2 : ℝ) ^ m) ^ κ * dimFactor B = C * D ^ m := by
      rw [mul_rpow (zero_le_one.trans h₂κ) (pow_nonneg zero_le_two m),
        ← rpow_natCast_mul zero_le_two, mul_comm (m : ℝ), rpow_mul_natCast zero_le_two]
      unfold C D
      ring
    rw [he]
    refine le_trans (le_of_eq ?_) hm
    change loss K t m * (C * D ^ m) ^ 5 = _
    unfold loss
    ring

theorem cutoff {z L κ : ℝ} {m : ℕ} (hκ : 1 ≤ κ) (hL : 1 ≤ L)
    (hm : ((2 * m + 2 : ℕ) : ℝ) * κ ≤ L) (hz : (2 : ℝ) ^ L ≤ z) :
    ∃ y : ℝ, 2 ≤ y ∧ y ≤ z ∧ log z = L * log y ∧ cost y m ≤ z ^ (1 / κ) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hκ₀ := zero_lt_one.trans_le hκ
  have hz₁ : 1 ≤ z := (one_le_rpow one_le_two hL₀.le).trans hz
  have hz₀ := zero_lt_one.trans_le hz₁
  refine ⟨z ^ (1 / L), ?_, ?_, ?_, ?_⟩
  · have h := rpow_le_rpow (rpow_pos_of_pos zero_lt_two L).le hz (one_div_pos.mpr hL₀).le
    rwa [← rpow_mul zero_le_two, mul_one_div_cancel hL₀.ne', rpow_one] at h
  · exact (rpow_le_rpow_of_exponent_le hz₁ (div_le_one_of_le₀ hL hL₀.le)).trans_eq (rpow_one _)
  · rw [log_rpow hz₀, ← mul_assoc, mul_one_div_cancel hL₀.ne', one_mul]
  · rw [cost, ← rpow_mul_natCast hz₀.le, one_div, inv_mul_eq_div]
    apply rpow_le_rpow_of_exponent_le hz₁
    rw [div_le_div_iff₀ hL₀ hκ₀, one_mul]
    exact hm

end
end LargeSieve.Pre
