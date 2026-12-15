import Law
import LawWeak
import Prefix

/-! Uniform approximation of strict distribution functions under first-moment discrepancy. -/

namespace LargeSieve
open Real Finset MeasureTheory Filter
open scoped Topology

variable {κ ε : ℝ} {μ : Measure ℝ} {P : Factors} {g t : ℕ → ℝ}

private theorem atomic_data (h : Regular κ ε P g t) :
    (∑ d ∈ P.powerset, V P g * density (odds g) d) = 1 ∧
    ∀ d ∈ P.powerset, 0 ≤ V P g * density (odds g) d ∧ 0 ≤ size t d := by
  refine ⟨by simpa [mean] using Moment.const h.good t 1, fun d hd => ⟨Moment.weight h.good hd, ?_⟩⟩
  exact sum_nonneg fun p hp => (h.cost p (mem_powerset.mp hd hp)).1.le

private theorem regular_laplace (h : Law κ μ) {E : ℕ → ℝ}
    (hE : Tendsto E atTop (𝓝 0)) (hpos : ∀ i, 0 < E i)
    (P : ℕ → Factors) (g t : ℕ → ℕ → ℝ) (hr : ∀ i, Regular κ (E i) (P i) (g i) (t i))
    (s : ℝ) : Tendsto (fun i => mean (P i) (g i) (t i) (fun x => exp (-s*x))) atTop
      (𝓝 (∫ x, exp (-s*x) ∂μ)) := by
  rw [h.transform]
  have hA : Tendsto (fun i => 2 * E i) atTop (𝓝 0) := by simpa using hE.const_mul 2
  refine (bernoulli_laplace_of_prefix (κ := κ) P g t hA hE ?_ s).congr' ?_
  · filter_upwards with i
    exact ⟨mul_nonneg (by norm_num) (hpos i).le,
      fun p hp => ⟨((hr i).cost p hp).1.le, ((hr i).cost p hp).2⟩,
      fun _ hp => ⟨(hr i).mass hp, (hr i).atom hp⟩, (hr i).discrepancy⟩
  · exact Eventually.of_forall fun i =>
      bernoulli_laplace_eq (P i) (g i) (t i) (fun p hp => ((hr i).good p hp).2) s

private theorem cdf_error_tendsto (h : Law κ μ) (hk : 1 ≤ κ) {E : ℕ → ℝ}
    (hE : Tendsto E atTop (𝓝 0)) (hpos : ∀ i, 0 < E i)
    (P : ℕ → Factors) (g t : ℕ → ℕ → ℝ) (hr : ∀ i, Regular κ (E i) (P i) (g i) (t i))
    {v : ℝ} {w : ℕ → ℝ} (hw : Tendsto (fun i => min 1 (exp (-w i))) atTop (𝓝 v)) :
    Tendsto (fun i => |cdf (P i) (g i) (t i) (w i) - μ.real (Set.Iio (w i))|) atTop (𝓝 0) := by
  let _ := h.prob
  let _ := h.diffuse hk
  have hv : ∀ᵐ x ∂μ, exp (-x) ≠ v := by
    by_cases he : ∃ a : ℝ, exp (-a) = v
    · obtain ⟨a, rfl⟩ := he
      filter_upwards [μ.ae_ne a] with x hx
      exact fun heq => hx (neg_injective (exp_injective heq))
    · exact Eventually.of_forall fun x heq => he ⟨x, heq⟩
  have hfin := laplace_strict_cdf_tendsto (fun i => (P i).powerset)
    (fun i d => V (P i) (g i) * density (odds (g i)) d) (fun i => size (t i))
    h.support (Eventually.of_forall fun i => atomic_data (hr i))
    (fun n => regular_laplace h hE hpos P g t hr n) hv hw
  have hlim := (hfin.sub (compact_cdf_tendsto h.support hv hw)).abs
  simpa only [cdf, mean, mul_ite, mul_one, mul_zero, sum_filter, sub_self, abs_zero] using hlim

/-- One discrepancy tolerance works simultaneously for all finite models and strict cutoffs. -/
theorem Law.uniform_cdf {κ : ℝ} {μ : Measure ℝ} (h : Law κ μ) (hk : 1 ≤ κ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (P : Factors) (g t : ℕ → ℝ), Regular κ ε P g t →
      ∀ v : ℝ, |cdf P g t v - μ.real (Set.Iio v)| ≤ δ := by
  by_contra! hbad
  let E := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < E n := by unfold E; positivity
  have hE : Tendsto E atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P g t hr w hfail using fun n => hbad (E n) (hpos n)
  have hmem (n : ℕ) : min 1 (exp (-w n)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩
  obtain ⟨v, _, φ, hφ, hw⟩ := isCompact_Icc.tendsto_subseq hmem
  have hlim := cdf_error_tendsto h hk (hE.comp hφ.tendsto_atTop) (fun n => hpos (φ n))
    (P ∘ φ) (g ∘ φ) (t ∘ φ) (fun n => hr (φ n)) (v := v) (w := w ∘ φ) hw
  exact hδ.not_ge (ge_of_tendsto' hlim fun n => (hfail (φ n)).le)

end LargeSieve
