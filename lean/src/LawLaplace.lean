import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative partial summation and the Bernoulli Laplace limit. -/

open Real Finset Filter MeasureTheory
open scoped Topology

namespace LargeSieve

variable {κ : ℝ}

private theorem weighted_prefix_integral {ι : Type*} (P : Finset ι) (a y : ι → ℝ)
    (hy : ∀ p ∈ P, y p ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    let F := fun x => (∑ p ∈ P with y p < x, a p) * deriv f x
    IntervalIntegrable F volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, F x) = (∑ p ∈ P, a p) * f 1 - ∑ p ∈ P, a p * f (y p) := by
  let q := fun p x => a p * (deriv f x - Set.indicator {z | z ≤ y p} (deriv f) x)
  have hi := (hf.continuous_deriv le_rfl).intervalIntegrable (μ := volume) 0 1
  have hi' (p : ι) : IntervalIntegrable (Set.indicator {z | z ≤ y p} (deriv f)) volume 0 1 :=
    intervalIntegrable_iff.mpr (hi.def'.indicator measurableSet_Iic)
  have hq (p : ι) (_ : p ∈ P) : IntervalIntegrable (q p) volume 0 1 :=
    (hi.sub (hi' p)).const_mul _
  have eq : (fun x => (∑ p ∈ P with y p < x, a p) * deriv f x) =
      (fun x => ∑ p ∈ P, q p x) := by
    funext x
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : y p < x
    · simp [q, Set.indicator, h, not_le.mpr h]
    · simp [q, Set.indicator, h, le_of_not_gt h]
  dsimp only
  rw [eq]
  constructor
  · rw [show (fun x => ∑ p ∈ P, q p x) = ∑ p ∈ P, q p by ext x; simp]
    exact IntervalIntegrable.sum P hq
  have ftc (b : ℝ) : (∫ x in (0 : ℝ)..b, deriv f x) = f b - f 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable one_ne_zero x)
      ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [intervalIntegral.integral_finsetSum hq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  dsimp only [q]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi (hi' p),
    intervalIntegral.integral_indicator (hy p hp), ftc, ftc]
  ring

/-- Uniform discrepancy for strict prefixes controls every continuously differentiable test. -/
theorem weighted_prefix_test_bound {ι : Type*} (P : Finset ι) (a y : ι → ℝ)
    (hy : ∀ p ∈ P, y p ∈ Set.Ico (0 : ℝ) 1) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {E D : ℝ} (hE : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(∑ p ∈ P with y p < x, a p) - κ*x| ≤ E)
    (hD : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖deriv f x‖ ≤ D) :
    |(∑ p ∈ P, a p * f (y p)) - κ * ∫ x in (0 : ℝ)..1, f x| ≤ E * (|f 1| + D) := by
  have htot := hE 1 ⟨by norm_num, le_rfl⟩
  rw [filter_true_of_mem (fun p hp => (hy p hp).2)] at htot
  obtain ⟨hF, hint⟩ := weighted_prefix_integral P a y (fun p hp =>
    ⟨(hy p hp).1, (hy p hp).2.le⟩) hf
  have hG : IntervalIntegrable (fun x => x * deriv f x) volume 0 1 :=
    (continuous_id.mul (hf.continuous_deriv le_rfl)).intervalIntegrable _ _
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := id) (u' := fun _ => (1 : ℝ)) (v := f) (v' := deriv f) (a := 0) (b := 1)
    continuous_id.continuousOn hf.continuous.continuousOn (fun x _ => hasDerivAt_id x)
    (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
    intervalIntegrable_const ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
  simp only [id_eq, zero_mul, sub_zero, one_mul] at hparts
  have hdiff : |∫ x in (0 : ℝ)..1, (∑ p ∈ P with y p < x, a p) * deriv f x -
      κ * (x * deriv f x)| ≤ E*D := by
    rw [← Real.norm_eq_abs]
    have e : 0 ≤ E := (abs_nonneg _).trans htot
    convert intervalIntegral.norm_integral_le_of_norm_le_const (C := E*D)
      (a := 0) (b := 1) (f := fun x => (∑ p ∈ P with y p < x, a p) * deriv f x -
        κ * (x * deriv f x)) ?_ using 1
    · norm_num
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hx' := Set.Ioc_subset_Icc_self hx
    rw [← mul_assoc, ← sub_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hE x hx') (hD x hx') (norm_nonneg _) e
  rw [intervalIntegral.integral_sub hF (hG.const_mul κ), hint,
    intervalIntegral.integral_const_mul, hparts] at hdiff
  have hprod := mul_le_mul_of_nonneg_right htot (abs_nonneg (f 1))
  rw [← abs_mul] at hprod
  rw [abs_le] at hprod hdiff ⊢
  constructor <;> linarith only [hprod.1, hprod.2, hdiff.1, hdiff.2]

private theorem log_one_add_remainder {x : ℝ} (hx : |x| ≤ 1/2) :
    |log (1+x) - x| ≤ 2 * |x|^2 := by
  have hlo : 1/2 ≤ 1+x := by linarith [(abs_le.mp hx).1]
  have hx' : 0 < 1+x := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx')
  rw [log_inv] at h
  have haux := mul_le_mul_of_nonneg_right h hx'.le
  rw [sub_mul, inv_mul_cancel₀ hx'.ne'] at haux
  rw [sq_abs, abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hx'
    linarith only [haux, mul_le_mul_of_nonneg_left hlo (sq_nonneg x)]
  · linarith [log_le_sub_one_of_pos hx', sq_nonneg x]

private theorem product_test_bound {ι : Type*} (P : Finset ι) (a y : ι → ℝ)
    (hy : ∀ p ∈ P, y p ∈ Set.Ico (0 : ℝ) 1) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {E D M A : ℝ} (hE : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(∑ p ∈ P with y p < x, a p) - κ*x| ≤ E)
    (hD : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖deriv f x‖ ≤ D)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ M) (ha : ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ A)
    (hA : 0 ≤ A) (hs : A*M ≤ 1/2) (he : E ≤ 1) :
    0 < (∏ p ∈ P, (1 + a p * f (y p))) ∧
    |log (∏ p ∈ P, (1 + a p * f (y p))) - κ * ∫ x in (0 : ℝ)..1, f x| ≤
      2 * (κ + 1) * A*M^2 + E * (|f 1| + D) := by
  have ht := hE 1 ⟨by norm_num, le_rfl⟩
  rw [filter_true_of_mem (fun p hp => (hy p hp).2)] at ht
  have hsum : (∑ p ∈ P, a p) ≤ κ + 1 := by linarith [(abs_le.mp ht).2]
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨by norm_num, le_rfl⟩)
  have h1 (p) (hp : p ∈ P) : |a p * f (y p)| ≤ a p*M := by
    rw [abs_mul, abs_of_nonneg (ha p hp).1, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _ ⟨(hy p hp).1, (hy p hp).2.le⟩) (ha p hp).1
  have h2 (p) (hp : p ∈ P) : |a p * f (y p)| ≤ A*M :=
    (h1 p hp).trans (mul_le_mul_of_nonneg_right (ha p hp).2 hm)
  have hp (p) (hp : p ∈ P) : 0 < 1 + a p * f (y p) := by
    linarith [(abs_le.mp ((h2 p hp).trans hs)).1]
  refine ⟨prod_pos hp, ?_⟩
  rw [Real.log_prod (fun p h => (hp p h).ne')]
  refine (abs_sub_le _ (∑ p ∈ P, a p * f (y p)) _).trans (add_le_add ?_
    (weighted_prefix_test_bound P a y hy hf hE hD))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ P, 2 * A * M^2 * a p := by
      refine sum_le_sum fun p h => (log_one_add_remainder ((h2 p h).trans hs)).trans ?_
      have hmul := mul_le_mul (h2 p h) (h1 p h) (abs_nonneg _) (mul_nonneg hA hm)
      rw [sq]
      linarith only [hmul]
    _ ≤ 2 * (κ + 1) * A*M^2 := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ A*M^2 by positivity)]

/-- Both the existence grid and the sieve model have weighted jump prefixes tending to `κ*x`. -/
theorem bernoulli_laplace_of_prefix {ι : Type*} {l : Filter ι}
    (P : ι → Finset ℕ) (g y : ι → ℕ → ℝ) {A E : ι → ℝ}
    (hA : Tendsto A l (𝓝 0)) (hE : Tendsto E l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 ≤ A i ∧
      (∀ p ∈ P i, y i p ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ p ∈ P i, 0 ≤ g i p * y i p ∧ g i p * y i p ≤ A i) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |(∑ p ∈ P i with y i p < x, g i p * y i p) - κ*x| ≤ E i)
    (t : ℝ) :
    Tendsto (fun i => ∏ p ∈ P i, (1 - g i p + g i p * exp (-t * y i p))) l
      (𝓝 (exp (κ * ∫ y in (0 : ℝ)..1, (exp (-t*y) - 1) / y))) := by
  let f := dslope (fun y : ℝ => exp (-t*y)) 0
  have hf : ContDiff ℝ 1 f := by
    apply AnalyticOnNhd.contDiff
    intro x _
    exact (show AnalyticAt ℝ (fun y : ℝ => exp (-t*y)) x by fun_prop).dslope 0
  have hmul (y : ℝ) : y * f y = exp (-t*y) - 1 := by
    simpa only [sub_zero, smul_eq_mul, mul_zero, exp_zero] using
      sub_smul_dslope (fun z : ℝ => exp (-t*z)) 0 y
  have hint : (∫ y in (0 : ℝ)..1, (exp (-t*y) - 1) / y) = ∫ y in (0 : ℝ)..1, f y := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with y hy
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    rw [← hmul, mul_div_cancel_left₀ _ hy.1.ne']
  rw [hint]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  let F := fun i => ∏ p ∈ P i, (1 - g i p + g i p * exp (-t * y i p))
  have hsmall : ∀ᶠ i in l, A i * M ≤ 1/2 :=
    (hA.mul_const M).eventually (ge_mem_nhds (by simp))
  have hbound : ∀ᶠ i in l, 0 < F i ∧
      |log (F i) - κ * ∫ x in (0 : ℝ)..1, f x| ≤ 2 * (κ + 1) * A i*M^2 + E i * (|f 1| + D) := by
    filter_upwards [hp, hsmall, hE.eventually (ge_mem_nhds zero_lt_one)] with i hi hs he
    obtain ⟨hAi, hy, ha, hd⟩ := hi
    let a := fun p => g i p * y i p
    have heq : F i = ∏ p ∈ P i, (1 + a p * f (y i p)) := by
      refine prod_congr rfl fun p _ => ?_
      dsimp only [a]
      rw [mul_assoc (g i p) (y i p), hmul]
      ring
    rw [heq]
    exact product_test_bound (P i) a (y i) hy hf hd hD hM ha hAi hs he
  have ht : Tendsto (fun i => log (F i)) l (𝓝 (κ * ∫ x in (0 : ℝ)..1, f x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz := ((hA.const_mul (2 * (κ + 1))).mul_const (M^2)).add (hE.mul_const (|f 1| + D))
    simp only [mul_zero, zero_mul, add_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ => norm_nonneg _)
      (hbound.mono fun i hi => by rw [Real.norm_eq_abs]; exact hi.2)
  exact ht.rexp.congr' (hbound.mono fun i hi => exp_log hi.1)

/-- Exact finite transform of the squarefree model with atom weights `V(w) h(d)`. -/
theorem bernoulli_laplace_eq {ι : Type*} (P : Finset ι) (g y : ι → ℝ)
    (hg : ∀ p ∈ P, g p < 1) (t : ℝ) :
    (∏ p ∈ P, (1 - g p + g p * exp (-t * y p))) =
      ∑ d ∈ P.powerset, ((∏ p ∈ P, (1 - g p)) * (∏ p ∈ d, g p / (1-g p))) *
        exp (-t * ∑ p ∈ d, y p) := by
  have heq : (∏ p ∈ P, (1 - g p + g p * exp (-t * y p))) =
      (∏ p ∈ P, (1 - g p)) * ∏ p ∈ P, (1 + g p / (1-g p) * exp (-t * y p)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hn := sub_ne_zero.mpr (hg p hp).ne'
    field_simp
  rw [heq, prod_one_add, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [prod_mul_distrib, mul_sum, Real.exp_sum, mul_assoc]

end LargeSieve
