import Model
import Fill
import Pre
import Asymptotic
import CovCover

/-! First-hit lower sieve in large real dimension, with unweighted remainders. -/
namespace LargeSieve
open Real

/-- A common pair of absolute constants for the lower sieve and its applications. -/
theorem first_hit_all :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      (∀ κ : ℝ, κ₀ ≤ κ → ∀ B : ℝ, 0 ≤ B →
        Lower R₁ κ B (level κ C) (κ ^ (-(3/2 : ℝ))) ∧
        SieveLimit κ B (level κ C) (κ ^ (-(3/2 : ℝ))) ∧ Quantitative κ B (level κ C)) ∧
      (∀ k : ℕ, κ₀ ≤ (k : ℝ) → CoverBound k (level k (C+1))) := by
  obtain ⟨A,κ₀,hA,h₀,hreg⟩ := regular_large_dimension
  let C := 4*A+1
  have hC : 0 < C := by unfold C; linarith
  have h₀' : 0 < κ₀ := by linarith
  have lower (κ : ℝ) (hk : κ₀ ≤ κ) (B : ℝ) (hB : 0 ≤ B) :
      Lower R₁ κ B (level κ C) (κ ^ (-(3/2 : ℝ))) := by
    have hk' := h₀.trans hk
    have hk₁ : 1 ≤ κ := by linarith
    have hs : 1 < level κ (4*A) := by
      unfold level
      linarith [div_pos (show 0 < 4*A by linarith) (h₀'.trans_le hk)]
    rw [show level κ C = level κ (4*A) + 1/κ by unfold level C; ring]
    exact unweight hk₁ hB hs (lower_of_regular hk₁ hB hs (hreg κ hk))
  refine ⟨C,κ₀,hC,h₀',?_,?_⟩
  · intro κ hk B hB
    have hl := lower κ hk B hB
    exact ⟨hl, limit_of_lower hl, quantitative_of_lower (rpow_pos_of_pos (h₀'.trans_le hk) _) hl⟩
  · intro k hk
    have hk' := h₀.trans hk
    have hk₀ := h₀'.trans_le hk
    have hk₁ : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
    have hs : 1 < level k C := by unfold level; linarith [div_pos hC hk₀]
    refine cover_of_lower hk₁ hs (rpow_pos_of_pos hk₀ _) (lower k hk) ?_
    unfold level
    exact add_lt_add_right (div_lt_div_of_pos_right (lt_add_one C) hk₀) _

theorem first_hit_lower :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ B : ℝ, 0 ≤ B →
      Lower R₁ κ B (level κ C) (κ ^ (-(3/2 : ℝ))) := by
  obtain ⟨C,N,hC,hN,h,_⟩ := first_hit_all
  exact ⟨C,N,hC,hN,fun κ hk B hB => (h κ hk B hB).1⟩

theorem first_hit_liminf :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ B : ℝ, 0 ≤ B →
      SieveLimit κ B (level κ C) (κ ^ (-(3/2 : ℝ))) := by
  obtain ⟨C,N,hC,hN,h,_⟩ := first_hit_all
  exact ⟨C,N,hC,hN,fun κ hk B hB => (h κ hk B hB).2.1⟩

theorem first_hit_quantitative :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ B : ℝ, 0 ≤ B →
      Quantitative κ B (level κ C) := by
  obtain ⟨C,N,hC,hN,h,_⟩ := first_hit_all
  exact ⟨C,N,hC,hN,fun κ hk B hB => (h κ hk B hB).2.2⟩

theorem first_hit_cover :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ k : ℕ, κ₀ ≤ (k : ℝ) →
      CoverBound k (level k (C+1)) := by
  obtain ⟨C,N,hC,hN,_,h⟩ := first_hit_all
  exact ⟨C,N,hC,hN,h⟩

end LargeSieve
