import DensDefs
import DensMoment
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Four bounded continuous derivatives for the limiting density. -/

open MeasureTheory Real Filter Set
open Complex (I)
open scoped Topology

namespace LargeSieve
namespace Density

variable {κ : ℝ} {μ : Measure ℝ}

private noncomputable def kernel (μ : Measure ℝ) (j : ℕ) (x w : ℝ) : ℂ :=
  wave w x * ((freq w : ℂ) * I)^j * spectrum μ w

private noncomputable def jet (μ : Measure ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  ∫ w, kernel μ j x w

private theorem kernel_norm (μ : Measure ℝ) (j : ℕ) (x w : ℝ) :
    ‖kernel μ j x w‖ = moment μ j w := by
  simp [kernel, moment]

private theorem kernel_continuous [IsProbabilityMeasure μ] (j : ℕ) (x : ℝ) :
    Continuous (kernel μ j x) := by
  unfold kernel
  apply Continuous.mul _ spectrum_continuous
  unfold wave freq
  fun_prop

private theorem kernel_deriv (μ : Measure ℝ) (j : ℕ) (x w : ℝ) :
    HasDerivAt (fun y => kernel μ j y w) (kernel μ (j+1) x w) x := by
  have hd := (((hasDerivAt_id' x).ofReal_comp.const_mul (freq w : ℂ)).mul_const I).cexp
  unfold kernel wave
  convert (hd.mul_const (((freq w : ℂ) * I)^j)).mul_const (spectrum μ w) using 1
  rw [pow_succ, Complex.ofReal_one]
  ring

private theorem jet_continuous [IsProbabilityMeasure μ] {j : ℕ}
    (hi : Integrable (moment μ j)) : Continuous (jet μ j) := by
  refine continuous_of_dominated (fun x => (kernel_continuous j x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun w => (kernel_norm μ j x w).le) hi ?_
  exact Eventually.of_forall fun w => continuous_iff_continuousAt.mpr fun x =>
    (kernel_deriv μ j x w).continuousAt

private theorem jet_deriv [IsProbabilityMeasure μ] {j : ℕ}
    (h0 : Integrable (moment μ j)) (h1 : Integrable (moment μ (j+1))) (x : ℝ) :
    HasDerivAt (fun y => (jet μ j y).re) (jet μ (j+1) x).re x := by
  have hi : Integrable (kernel μ j x) :=
    h0.mono' (kernel_continuous j x).aestronglyMeasurable
      (Eventually.of_forall fun w => (kernel_norm μ j x w).le)
  have hd : HasDerivAt (jet μ j) (jet μ (j+1) x) x :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := kernel μ j) (F' := kernel μ (j+1)) (s := univ) univ_mem
      (Eventually.of_forall fun y => (kernel_continuous j y).aestronglyMeasurable) hi
      (kernel_continuous (j+1) x).aestronglyMeasurable
      (Eventually.of_forall fun w y _ => (kernel_norm μ (j+1) y w).le)
      h1 (Eventually.of_forall fun w y _ => kernel_deriv μ j y w)).2
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd

private theorem cdf_jet [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hi : Integrable (moment μ 0)) (x : ℝ) :
    HasDerivAt (fun t => μ.real (Iio t)) (jet μ 0 x).re x := by
  have hs : Integrable (spectrum μ) := by
    refine hi.mono' spectrum_continuous.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    simp [moment]
  have hc := jet_continuous hi
  let a := x - 1
  have hd : HasDerivAt (fun u => ∫ t in a..u, jet μ 0 t) (jet μ 0 x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).add_const
    (μ.real (Iio a))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show a < x by unfold a; linarith)] with u hu
  change μ.real (Iio u) = (∫ t in a..u, jet μ 0 t).re + μ.real (Iio a)
  rw [intervalIntegral.integral_of_le (show a ≤ u from le_of_lt hu), ← integral_Ico_eq_integral_Ioc]
  have he := inverse_interval (continuous_strict_cdf μ) hs (show a ≤ u from le_of_lt hu)
  simpa only [jet, kernel, pow_zero, mul_one, Complex.ofReal_re, sub_add_cancel] using
    (congrArg (fun z : ℂ => z.re + μ.real (Iio a)) he).symm

theorem exists_of_twelve (h : Law κ μ) (hk : 12 ≤ κ) :
    Nonempty (Dens (256^3) κ μ) := by
  let _ := h.prob
  let _ := h.diffuse (by linarith)
  have hi (j : ℕ) (hj : j ≤ 4) := (moment_bound h hk hj).1
  have hc (j : ℕ) (hj : j ≤ 4) : Continuous (fun x => (jet μ j x).re) :=
    Complex.continuous_re.comp (jet_continuous (hi j hj))
  have hd (j : ℕ) (hj : j + 1 ≤ 4) := jet_deriv (hi j (by omega)) (hi (j+1) hj)
  have hb (j : ℕ) (hj : j ≤ 4) (x : ℝ) : |(jet μ j x).re| ≤ 256^3 / (√κ)^(j+1) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    simp_rw [kernel_norm]
    exact (moment_bound h hk hj).2
  exact ⟨{
    p := fun x => (jet μ 0 x).re
    p1 := fun x => (jet μ 1 x).re
    p2 := fun x => (jet μ 2 x).re
    p3 := fun x => (jet μ 3 x).re
    p4 := fun x => (jet μ 4 x).re
    cont := hc 0 (by decide)
    cont1 := hc 1 (by decide)
    cont2 := hc 2 (by decide)
    cont3 := hc 3 (by decide)
    cont4 := hc 4 (by decide)
    cdf_deriv := cdf_jet (hi 0 (by decide))
    deriv := hd 0 (by decide)
    deriv1 := hd 1 (by decide)
    deriv2 := hd 2 (by decide)
    deriv3 := hd 3 (by decide)
    bound := by simpa using hb 0 (by decide)
    bound1 := hb 1 (by decide)
    bound2 := hb 2 (by decide)
    bound3 := hb 3 (by decide)
    bound4 := hb 4 (by decide)
  }⟩

end Density

theorem dens_exists :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ κ : ℝ in atTop, ∀ μ : Measure ℝ, Law κ μ → Nonempty (Dens K κ μ) := by
  refine ⟨256^3, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (12 : ℝ)] with κ hk μ h
  exact Density.exists_of_twelve h hk

end LargeSieve
