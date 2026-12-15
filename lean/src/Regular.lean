import Statement

namespace LargeSieve
open Finset
noncomputable section

/-- Discrepancy of the first-moment measure, after adding independent labels. -/
structure Regular (κ ε : ℝ) (P : Factors) (g t : ℕ → ℝ) : Prop where
  good : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1
  cost : ∀ p ∈ P, 0 < t p ∧ t p < 1
  sorted : ∀ p ∈ P, ∀ q ∈ P, p < q → t p ≤ t q
  discrepancy : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |(∑ p ∈ P with t p < x, g p * t p) - κ * x| ≤ ε

def budget (P : Factors) (t : ℕ → ℝ) (s : ℝ) : Finset Factors :=
  P.powerset.filter fun d => size t d < s

def RegularLower (κ s ρ : ℝ) : Prop :=
  ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
  ∀ (P : Factors) (g t : ℕ → ℝ), Regular κ ε P g t →
  ∀ (Ω : Type) (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
  (∀ x ∈ a, 0 ≤ w x) → 0 < X →
  remainder (budget P t s) (fun d => intersectionMass a w hits d - X * density g d)
    ≤ η * (X * V P g) →
  ρ * (X * V P g) ≤ survivors a w hits P

end
end LargeSieve
