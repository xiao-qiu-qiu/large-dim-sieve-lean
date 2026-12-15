import Statement

/-! The finite Bernoulli averages in FirstHit, §2. -/
namespace LargeSieve
open Finset
noncomputable section

def later (P : Factors) (p : ℕ) : Factors := P.filter (p < ·)

def L (y : ℝ) : ℝ := if 0 < y then y + 1 / 2 else 0

def mean (P : Factors) (g t : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ d ∈ P.powerset, (V P g * density (odds g) d) * f (size t d)

def cdf (A : Factors) (g t : ℕ → ℝ) (v : ℝ) : ℝ :=
  mean A g t (fun x => if x < v then 1 else 0)

def diffMean (A : Factors) (g t : ℕ → ℝ) (u y : ℝ) : ℝ :=
  mean A g t (fun x => L (y - x) - L (y - u - x))

/-- Lean's division gives zero when the earlier-label probability vanishes. -/
def projLoss (A : Factors) (g t : ℕ → ℝ) (u y : ℝ) : ℝ :=
  diffMean A g t u y ^ 2 / cdf A g t (y + (1 - u) / 2)

def phi (P : Factors) (g t : ℕ → ℝ) (r : ℝ) : ℝ :=
  mean P g t (fun x => L (r - x) ^ 2) -
    ∑ p ∈ P, g p * (1 - g p) *
      mean (later P p) g t (fun x => projLoss (earlier P p) g t (t p) (r - x))

end
end LargeSieve
