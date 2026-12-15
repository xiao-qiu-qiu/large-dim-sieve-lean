import LossBounds
import RatioBound
import Dens
import LawScale
import Gain
import Tiny
import SumLoss
import SumLossSmall
import Positive

/-! Close the regular model using a fixed positive cutoff. All estimates below
the cutoff are simultaneous in the number of labels and use radius averaging. -/
namespace LargeSieve
open Real Finset MeasureTheory Filter
open Loss

noncomputable section
variable {P : Factors} {g t : ℕ → ℝ} {κ ε η δ K C H A : ℝ}
    {μ : Measure ℝ} {d : Dens K κ μ}

private theorem positive_marks [IsFiniteMeasure μ] (hK : 1 ≤ K) (hH : 1 ≤ H)
    (tail : SmoothTail K H) (hR : RatioBound C K κ d)
    (hk : 4 ≤ κ) (h : Regular κ ε P g t) (he : ε ≤ 1/8)
    (hδ : 0 < δ) (hη : 0 < η) (hη₁ : η ≤ δ/√κ) (hη₂ : η ≤ 1/κ^2)
    (hc : ∀ p ∈ P, (∀ v : ℝ, |cdf (P.erase p) g t v - μ.real (Set.Iio v)| ≤ η) ∧
      (δ ≤ t p → ∀ v : ℝ, |cdf (earlier P p) g t v - μ.real (Set.Iio (v/t p))| ≤ η))
    (r : ℝ) :
    (∑ p ∈ P with δ ≤ t p, varWeight g p * charge P g t r p) ≤
      100 * costBound K C H / √κ := by
  have hB := bound_base K hR.pos hH
  have hk₀ : 0 < κ := by linarith
  have hs := sqrt_pos.mpr hk₀
  have hs' : √κ ≤ κ := sqrt_le_iff.mpr ⟨hk₀.le, by nlinarith⟩
  refine sum_loss h hk he hδ (by linarith : 1 ≤ costBound K C H) ?_ ?_ ?_
  · intro p hp hd hu
    have hu₀ := (h.cost p hp).1
    exact (small_charge h.good hK hk hu₀ hu
      (hη₁.trans (div_le_div_of_nonneg_right hd hs.le)) (windows d (hc p hp).1) r).trans
        (mul_le_mul_of_nonneg_right hB (div_nonneg hu₀.le hs.le))
  · intro p hp hd hu hl
    exact (charges hK hH tail hR hk h he hp hu hη.le hη₂ (hc p hp).1
      ((hc p hp).2 hd) r).1 hl
  · intro p hp hd hl
    have hu := (one_div_le_one_div_of_le hs hs').trans hl
    exact (charges hK hH tail hR hk h he hp hu hη.le hη₂ (hc p hp).1
      ((hc p hp).2 hd) r).2 hl

private lemma cutoff {a b : ℝ} (hk : 4 ≤ κ) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : ℝ, ε ≤ δ →
      3 * (κ*δ + ε) / (b - a) ≤ 1 / √κ := by
  have hk₀ : 0 < κ := by linarith
  have hs := sqrt_pos.mpr hk₀
  have hw := sub_pos.mpr hab
  let δ := min 1 ((b-a) / (3*(κ+1)*√κ))
  refine ⟨δ, by unfold δ; positivity, min_le_left _ _, fun ε he => ?_⟩
  have hδ := (le_div_iff₀ (by positivity : 0 < 3*(κ+1)*√κ)).mp
    (show δ ≤ (b-a) / (3*(κ+1)*√κ) from min_le_right _ _)
  rw [div_le_div_iff₀ hw hs]
  linarith only [hδ, mul_le_mul_of_nonneg_right he hs.le]

private theorem close_model (law : Law κ μ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (tail : SmoothTail K H) (hR : RatioBound C K κ d)
    (hk : 4 ≤ κ) (hA : 1 ≤ A) (hA' : 4*A ≤ κ)
    (hmain : ∃ γ : ℝ, 0 < γ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ γ →
      ∀ (P : Factors) (g t : ℕ → ℝ), Regular κ ε P g t →
      (∀ v : ℝ, |cdf P g t v - μ.real (Set.Iio v)| ≤ γ) →
      (∀ p ∈ P, ∀ v : ℝ, |cdf (P.erase p) g t v - μ.real (Set.Iio v)| ≤ γ) →
      ∀ r ∈ Set.Icc (κ-1/2+A/κ) (κ-1/2+2*A/κ),
        (100 * costBound K C H + 11) / √κ ≤ ∑ p ∈ P, varWeight g p * t p *
          mean (P.erase p) g t (gain (center P g t) r (t p))) :
    RegularLower κ (level κ (4*A)) (κ ^ (-(3/2 : ℝ))) := by
  let _ := law.prob
  have hk₀ : 0 < κ := by linarith
  have hk₁ : 1 ≤ κ := by linarith
  have hs := sqrt_pos.mpr hk₀
  have hA₀ : 0 < A := by linarith
  let a := κ-1/2+A/κ
  let b := κ-1/2+2*A/κ
  have width : b-a = A/κ := by unfold a b; ring
  have hab : a < b := sub_pos.mp (width.symm ▸ div_pos hA₀ hk₀)
  have hw : b-a ≤ 1 := width.le.trans ((div_le_one hk₀).mpr (by linarith))
  obtain ⟨γ,hγ,hgain⟩ := hmain
  obtain ⟨δ,hδ,hδ',hsmall⟩ := cutoff hk hab
  let η := min γ (min (δ/√κ) (1/κ^2))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨τ,hτ,approx⟩ := law.uniform_marked hk₁ hδ hη
  let e := min (min τ γ) (min δ (1/8))
  have he : 0 < e := by unfold e; positivity
  have heτ : e ≤ τ := (min_le_left _ _).trans (min_le_left _ _)
  have heγ : e ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  have heδ : e ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have he' : e ≤ 1/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hηγ : η ≤ γ := min_le_left _ _
  have hη₁ : η ≤ δ/√κ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ 1/κ^2 := (min_le_right _ _).trans (min_le_right _ _)
  refine regular_lower_of_phi hk hA hA' he he' ?_
  intro Q G T h
  obtain ⟨hf,hm⟩ := approx Q G T (h.enlarge heτ)
  obtain ⟨r,hr,hl⟩ := tiny_radius_three h hab hw hδ hδ'
  refine ⟨r,hr,?_⟩
  have hg := hgain e he heγ Q G T h (fun v => (hf v).trans hηγ)
    (fun p hp v => ((hm p hp).1 v).trans hηγ) r hr
  have hu := positive_marks hK hH tail hR hk h he' hδ hη hη₁ hη₂ hm r
  have hb := add_le_add (hl.trans (hsmall e heδ)) hu
  have hsplit := sum_filter_add_sum_filter_not Q (fun p => T p < δ)
    (fun p => varWeight G p * charge Q G T r p)
  simp only [not_lt] at hsplit
  rw [hsplit] at hb
  rw [Moment.reduction h.good h.cost]
  have hsq := mul_nonneg (sq_nonneg (r + 1/2 - center Q G T))
    (Moment.cdf_bounds h.good T r).1
  refine le_trans ?_ (sub_le_sub (le_add_of_nonneg_left hsq |>.trans' hg) hb)
  exact le_of_eq (by ring)

theorem regular_large_dimension :
    ∃ A κ₀ : ℝ, 1 ≤ A ∧ 4 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      RegularLower κ (level κ (4*A)) (κ ^ (-(3/2 : ℝ))) := by
  obtain ⟨K,hK,hD⟩ := dens_exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 hD
  obtain ⟨C,hC,hRatio⟩ := density_ratios K hK
  obtain ⟨H,hH,htail⟩ := successor_tail K hK
  have hB := bound_base K hC hH
  obtain ⟨A,M,hA,hM,hgain⟩ := main_gain K hK (100 * costBound K C H + 11) (by linarith)
  refine ⟨A,max M (max N (4*A)),hA,hM.trans (le_max_left _ _),?_⟩
  intro κ hκ
  obtain ⟨hMκ,hNκ,hAκ⟩ := (show M ≤ κ ∧ N ≤ κ ∧ 4*A ≤ κ by simpa only [max_le_iff] using hκ)
  have hk := hM.trans hMκ
  have hk₁ : 1 ≤ κ := by linarith
  obtain ⟨μ,law⟩ := law_exists hk₁
  obtain ⟨d⟩ := hN κ hNκ μ law
  have hrat := hRatio κ hk₁ μ law d
  have hR : RatioBound C K κ d := ⟨hC,fun x => (hrat x).1,fun x => (hrat x).2⟩
  exact close_model law hK hH htail hR hk hA hAκ (hgain κ hMκ μ law d)

end
end LargeSieve
