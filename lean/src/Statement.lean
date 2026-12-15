import Buchstab
import Orthogonal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.ModEq

/-! Finite weighted samples. A squarefree modulus is represented by its set of primes. -/
namespace LargeSieve
open Finset Real
noncomputable section

def primes (z : ℝ) : Factors := (range ⌈z⌉₊).filter Nat.Prime

def moduli (P : Factors) (Y : ℝ) : Finset Factors :=
  P.powerset.filter fun d : Factors => (∏ p ∈ d, (p : ℝ)) < Y

def V (P : Factors) (g : ℕ → ℝ) : ℝ := ∏ p ∈ P, (1 - g p)

def loc (z : ℝ) (p : ℕ) : ℝ := log p / log z

def size (t : ℕ → ℝ) (d : Factors) : ℝ := ∑ p ∈ d, t p

def band (y w : ℝ) : Factors := (primes y).filter (fun p => w ≤ (p : ℝ))

def UpperDim (κ B z : ℝ) (g : ℕ → ℝ) : Prop :=
  (∀ p ∈ primes z, 0 ≤ g p ∧ g p < 1) ∧
  ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
    (V (band y w) g)⁻¹ ≤ (log y / log w) ^ κ * (1 + B / log w)

def R₁ (D : Finset Factors) (r : Factors → ℝ) : ℝ := ∑ d ∈ D, |r d|

def level (κ C : ℝ) : ℝ := 2 * κ + C / κ

def Lower (R : Finset Factors → (Factors → ℝ) → ℝ) (κ B s ρ : ℝ) : Prop :=
  ∃ Z η : ℝ, 0 < η ∧ ∀ z : ℝ, Z ≤ z → ∀ g : ℕ → ℝ, UpperDim κ B z g →
  ∀ (Ω : Type) (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
  (∀ x ∈ a, 0 ≤ w x) → 0 < X →
  R (moduli (primes z) (z ^ s)) (fun d => intersectionMass a w hits d - X * density g d)
    ≤ η * (X * V (primes z) g) →
  ρ * (X * V (primes z) g) ≤ survivors a w hits (primes z)

def CoverBound (k : ℕ) (s : ℝ) : Prop :=
  ∃ D : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ N →
    ∀ bad : ℕ → Finset ℤ, (∀ p ∈ P, (bad p).card ≤ min (p - 1) k) →
    ∀ (a : ℤ) (m : ℕ),
      (∀ n : ℤ, a ≤ n → n < a + m → ∃ p ∈ P, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)]) →
      (m : ℝ) ≤ D * (N : ℝ) ^ s

end
end LargeSieve
