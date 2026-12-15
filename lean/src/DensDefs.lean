import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Uniform bounds for the limiting density and its first four derivatives. -/

open MeasureTheory Real

namespace LargeSieve

structure Dens (K κ : ℝ) (μ : Measure ℝ) where
  p : ℝ → ℝ
  p1 : ℝ → ℝ
  p2 : ℝ → ℝ
  p3 : ℝ → ℝ
  p4 : ℝ → ℝ
  cont : Continuous p
  cont1 : Continuous p1
  cont2 : Continuous p2
  cont3 : Continuous p3
  cont4 : Continuous p4
  cdf_deriv : ∀ x, HasDerivAt (fun t => μ.real (Set.Iio t)) (p x) x
  deriv : ∀ x, HasDerivAt p (p1 x) x
  deriv1 : ∀ x, HasDerivAt p1 (p2 x) x
  deriv2 : ∀ x, HasDerivAt p2 (p3 x) x
  deriv3 : ∀ x, HasDerivAt p3 (p4 x) x
  bound : ∀ x, |p x| ≤ K / √κ
  bound1 : ∀ x, |p1 x| ≤ K / (√κ)^2
  bound2 : ∀ x, |p2 x| ≤ K / (√κ)^3
  bound3 : ∀ x, |p3 x| ≤ K / (√κ)^4
  bound4 : ∀ x, |p4 x| ≤ K / (√κ)^5

end LargeSieve
