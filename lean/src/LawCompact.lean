import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! Realization of pointwise limits of all exponential moments of positive atomic laws. -/

open Real Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace LargeSieve

variable {α ι : Type*} {l : Filter ι} [l.NeBot]

private theorem atomic_probability (P : Finset α) (a y : α → ℝ)
    (ha : ∀ p ∈ P, 0 ≤ a p) (hs : (∑ p ∈ P, a p) = 1) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ f : ℝ → ℝ,
      (∫ x, f x ∂(ν : Measure ℝ)) = ∑ p ∈ P, a p * f (y p) := by
  let ν := ∑ p ∈ P, ENNReal.ofReal (a p) • Measure.dirac (y p)
  have hν : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg ha, hs, ENNReal.ofReal_one]
  refine ⟨⟨ν, hν⟩, fun f => ?_⟩
  rw [ProbabilityMeasure.coe_mk]
  dsimp only [ν]
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun p hp => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha p hp), smul_eq_mul]
  · exact fun _ _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

private theorem moment_integrable_of_truncations (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x) (c : ℝ)
    (ht : Tendsto (fun n : ℕ => ∫ x, min (f x) (n : ℝ) ∂μ) atTop (𝓝 c)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = c := by
  have hm (n : ℕ) : Integrable (fun x => min (f x) (n : ℝ)) μ := by
    refine (integrable_const (n : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hpos _) (Nat.cast_nonneg _))]
    exact min_le_right _ _
  have hp (n : ℕ) : (0 : ℝ → ℝ) ≤ᵐ[μ] fun x => min (f x) (n : ℝ) :=
    Eventually.of_forall fun x => le_min (hpos _) (Nat.cast_nonneg _)
  have hc (x : ℝ) : Tendsto (fun n : ℕ => min (f x) (n : ℝ)) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn
    exact (min_eq_left hn).symm
  have hu := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (f := fun n x => ENNReal.ofReal (min (f x) (n : ℝ))) (F := fun x => ENNReal.ofReal (f x))
    (fun n => by fun_prop) (Eventually.of_forall fun x i j hij =>
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij)))
    (Eventually.of_forall fun x => ENNReal.tendsto_ofReal (hc x))
  have heq : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal c := by
    apply tendsto_nhds_unique hu
    exact (ENNReal.tendsto_ofReal ht).congr' (Eventually.of_forall fun n =>
      ofReal_integral_eq_lintegral_ofReal (hm n) (hp n))
  have hi : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hpos)).mpr (by rw [heq]; finiteness)⟩
  refine ⟨hi, tendsto_nhds_unique ?_ ht⟩
  exact integral_tendsto_of_tendsto_of_monotone hm hi
    (Eventually.of_forall fun _ _ _ h => min_le_min le_rfl (Nat.cast_le.mpr h))
    (Eventually.of_forall hc)

private theorem weak_moment (P : ι → Finset α) (a y : ι → α → ℝ)
    (ha : ∀ i, ∀ p ∈ P i, 0 ≤ a i p)
    (ν : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hν : ∀ i, ∀ f : ℝ → ℝ, (∫ x, f x ∂(ν i : Measure ℝ)) = ∑ p ∈ P i, a i p * f (y i p))
    (hw : Tendsto ν l (𝓝 μ)) (L : ℝ → ℝ)
    (hL : ∀ t : ℝ, Tendsto (fun i => ∑ p ∈ P i, a i p * exp (-t * y i p)) l (𝓝 (L t)))
    (t : ℝ) : Integrable (fun x => exp (-t*x)) (μ : Measure ℝ) ∧
      (∫ x, exp (-t*x) ∂(μ : Measure ℝ)) = L t := by
  let f := fun x : ℝ => exp (-t*x)
  have hf : Continuous f := by unfold f; fun_prop
  let J := fun n : ℕ => ∫ x, min (f x) (n : ℝ) ∂(μ : Measure ℝ)
  have ht (n : ℕ) : Tendsto (fun i => ∑ p ∈ P i, a i p * min (f (y i p)) (n : ℝ)) l
      (𝓝 (J n)) := by
    let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min (f x) (n : ℝ)) (by fun_prop) n (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (exp_pos _).le (Nat.cast_nonneg _))]
        exact min_le_right _ _)
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw g).congr'
      (Eventually.of_forall fun i => hν i g)
  have hb (n : ℕ) (hn : 0 < (n : ℝ)) :
      L t - L (2*t) / n ≤ J n ∧ J n ≤ L t := by
    constructor
    · refine le_of_tendsto_of_tendsto' ((hL t).sub ((hL (2*t)).div_const n)) (ht n) fun i => ?_
      rw [sum_div, ← sum_sub_distrib]
      refine sum_le_sum fun p hp => ?_
      have he : exp (-(2*t) * y i p) = f (y i p) ^ 2 := by
        rw [sq, show -(2*t) * y i p = -t*y i p + -t*y i p by ring, exp_add]
      rw [he, mul_div_assoc, ← mul_sub]
      refine mul_le_mul_of_nonneg_left (le_min (sub_le_self _ (by positivity)) ?_) (ha i p hp)
      change f (y i p) - f (y i p)^2 / n ≤ (n : ℝ)
      rw [sub_le_comm, le_div_iff₀ hn]
      nlinarith [sq_nonneg (f (y i p) - (n : ℝ))]
    · refine le_of_tendsto_of_tendsto' (ht n) (hL t) fun i => ?_
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (min_le_left _ _) (ha i p hp)
  apply moment_integrable_of_truncations _ f hf (fun _ => (exp_pos _).le) (L t)
  have hh : Tendsto (fun n : ℕ => L t - L (2*t) / n) atTop (𝓝 (L t)) := by
    simpa using (tendsto_const_nhds (x := L t)).sub
      ((tendsto_const_nhds (x := L (2*t))).div_atTop tendsto_natCast_atTop_atTop)
  have he : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
    (he.mono fun n hn => (hb n hn).1) (he.mono fun n hn => (hb n hn).2)

/-- A pointwise limit of all real exponential moments is realized by a probability
measure. Tightness uses the moment at `-1`, uniform integrability that at `2*t`. -/
theorem exists_law_of_atomic_laplace (P : ι → Finset α) (a y : ι → α → ℝ)
    (ha : ∀ i, ∀ p ∈ P i, 0 ≤ a i p ∧ 0 ≤ y i p) (hs : ∀ i, (∑ p ∈ P i, a i p) = 1)
    (L : ℝ → ℝ)
    (hL : ∀ t : ℝ, Tendsto (fun i => ∑ p ∈ P i, a i p * exp (-t * y i p)) l (𝓝 (L t))) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
      ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ ∧ (∫ x, exp (-t*x) ∂μ) = L t := by
  choose ν hν using fun i => atomic_probability (P i) (a i) (y i)
    (fun p hp => (ha i p hp).1) (hs i)
  let C := L (-1) + 1
  let K := fun n : ℕ => Set.Icc (0 : ℝ) (n : ℝ)
  let u := fun n : ℕ => (C / (n + 1 : ℝ)).toNNReal
  have hu : Tendsto u atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa only [toNNReal_zero] using tendsto_real_toNNReal
      ((tendsto_const_nhds (x := C)).div_atTop hn)
  have hcompact := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := K) hu (fun _ => isCompact_Icc) (Or.inl inferInstance)
  have htight : ∀ᶠ i in l, ∀ n, ν i (K n)ᶜ ≤ u n := by
    filter_upwards [(hL (-1)).eventually (ge_mem_nhds (show L (-1) < C by unfold C; linarith))]
      with i hi
    intro n
    rw [← ProbabilityMeasure.toNNReal_measureReal_eq_coeFn]
    apply Real.toNNReal_mono
    have hmeas : MeasurableSet (K n)ᶜ := measurableSet_Icc.compl
    rw [← integral_indicator_one hmeas, hν, le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1),
      sum_mul]
    refine le_trans (sum_le_sum ?_) hi
    intro p hp
    rw [mul_assoc, neg_neg, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (ha i p hp).1
    by_cases h : y i p ∈ K n
    · simp [Set.indicator, h, (exp_pos _).le]
    have hlt : (n : ℝ) < y i p := lt_of_not_ge fun hle => h ⟨(ha i p hp).2, hle⟩
    rw [Set.indicator_of_mem (Set.mem_compl h), Pi.one_apply, one_mul]
    exact (add_le_add_left hlt.le _).trans (add_one_le_exp _)
  obtain ⟨μ, hμ, hpt⟩ := hcompact.exists_mapClusterPt_of_frequently (f := ν) htight.frequently
  have hnonneg : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    have hub : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr hu
    apply ge_of_tendsto' hub
    intro n
    calc
      (μ : Measure ℝ).real {x | ¬ 0 ≤ x} ≤ (μ : Measure ℝ).real (K n)ᶜ := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        exact fun _ hx h => hx h.1
      _ ≤ u n := by rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]; exact_mod_cast hμ n
  refine ⟨μ, inferInstance, hnonneg, ?_⟩
  let l' := comap ν (𝓝 μ) ⊓ l
  have hl' : l'.NeBot := by
    unfold MapClusterPt ClusterPt at hpt
    rw [← Filter.push_pull', map_neBot_iff] at hpt
    exact hpt
  have hw : Tendsto ν l' (𝓝 μ) := tendsto_iff_comap.mpr inf_le_left
  exact weak_moment P a y (fun i p hp => (ha i p hp).1) ν μ hν hw L
    (fun t => (hL t).mono_left inf_le_right)

end LargeSieve
