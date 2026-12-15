import GainDensity
import GainMoment

/-! FirstHit §5. The half-unit shift cancels the affine part of each
discrepancy. The surviving term is evaluated by finite covariance. -/
namespace LargeSieve
open Finset MeasureTheory Real

namespace Gain

variable {P : Factors} {g t : ℕ → ℝ} {μ : Measure ℝ} {κ K r η A D : ℝ}

private lemma window (d : Dens K κ μ) (hK : 0 < K) (hk : 0 < κ)
    (hη : η ≤ 1/8) (hc : ∀ v : ℝ, |cdf P g t v - μ.real (Set.Iio v)| ≤ η) (M : ℝ) :
    cdf P g t (M + √κ / (8*K)) - cdf P g t (M - √κ / (8*K)) ≤ 1/2 := by
  let R := √κ / (8*K)
  have hs := sqrt_pos_of_pos hk
  have hR : 0 < R := div_pos hs (mul_pos (by norm_num) hK)
  have h := le_trans (le_abs_self _) (cdf_lipschitz d (M - R) (M + R))
  rw [abs_of_pos (by linarith : 0 < M + R - (M - R)),
    show K / √κ * (M + R - (M - R)) = 1/4 by unfold R; field_simp; ring] at h
  change cdf P g t (M + R) - cdf P g t (M - R) ≤ 1/2
  linarith only [h, hη, (abs_le.mp (hc (M + R))).2, (abs_le.mp (hc (M - R))).1]

private lemma discrepancy_bound (law : Law κ μ) (d : Dens K κ μ) (hk : 4 ≤ κ)
    (hg : Good P g) (hr : |r - κ| ≤ 1) (hη : η ≤ K / (√κ)^3)
    (hc : ∀ v : ℝ, |cdf P g t v - μ.real (Set.Iio v)| ≤ η)
    {u : ℝ} (hu : 0 < u ∧ u < 1) :
    |Moment.discrepancy P g t u r| ≤ 12 * (K / (√κ)^3) := by
  refine (Moment.affine_error hg (a := μ.real (Set.Iio r)) (b := d.p r)
    (E := 4 * (K / (√κ)^3)) hu.1 hu.2.le ?_).trans_eq (by ring)
  intro v hv
  have hv' : |v| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2, hu.1, hu.2]
  refine ((abs_sub_le _ _ _).trans
    (add_le_add ((hc (r + v)).trans hη) (affine law d hk hr v hv'))).trans_eq ?_
  ring

private lemma balance (hK : 0 < K) (hk : 0 < κ)
    (hA : 128*K*(D + 24*K) ≤ A) :
    D / √κ ≤ -(2 * κ * (12 * (K / (√κ)^3))) +
      A / (2*κ) * (√κ / (8*K) / 8) := by
  have hs := sqrt_pos_of_pos hk
  have hs₂ := sq_sqrt hk.le
  have h₁ : 2 * κ * (12 * (K / (√κ)^3)) = 24*K / √κ := by
    rw [show (√κ)^3 = κ * √κ by rw [pow_succ, hs₂]]
    field_simp
    ring
  have h₂ : A / (2*κ) * (√κ / (8*K) / 8) = A / (128*K) / √κ := by
    field_simp
    ring_nf
    rw [hs₂]
  rw [h₁, h₂, ← neg_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hs.le
  have h := (le_div_iff₀ (by positivity : 0 < 128*K)).mpr
    (show (D + 24*K) * (128*K) ≤ A from (mul_comm _ _).le.trans hA)
  linarith

theorem estimate (hK : 1 ≤ K) (hk : 4 ≤ κ) (hA : 1 ≤ A)
    (hD : 128*K*(D + 24*K) ≤ A) (ha : 4*A ≤ κ) (hs : (128*K)^2 ≤ κ)
    (law : Law κ μ) (d : Dens K κ μ)
    (hη : η ≤ 1/8) (hηa : η ≤ A/(2*κ)) (hηb : η ≤ K/(√κ)^3)
    {ε : ℝ} (hε : ε ≤ η) (h : Regular κ ε P g t)
    (hc : ∀ v : ℝ, |cdf P g t v - μ.real (Set.Iio v)| ≤ η)
    (herase : ∀ p ∈ P, ∀ v : ℝ, |cdf (P.erase p) g t v - μ.real (Set.Iio v)| ≤ η)
    (hr : r ∈ Set.Icc (κ-1/2+A/κ) (κ-1/2+2*A/κ)) :
    D / √κ ≤ ∑ p ∈ P, varWeight g p * t p *
      mean (P.erase p) g t (gain (center P g t) r (t p)) := by
  have hK' := zero_lt_one.trans_le hK
  have hk' : 0 < κ := by linarith
  have hA' := zero_lt_one.trans_le hA
  have hR : 16 ≤ √κ / (8*K) := by
    rw [le_div_iff₀ (by positivity : 0 < 8*K)]
    linarith [Real.le_sqrt_of_sq_le hs]
  have hr' : |r - κ| ≤ 1 := by
    have hup : 2*A / κ ≤ 1/2 := (div_le_iff₀ hk').mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith only [hup, hr.1, hr.2, div_pos hA' hk']
  have hcenter := abs_le.mp (h.center_close.trans (hε.trans hη))
  have hnear : |r - center P g t| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hr').1, (abs_le.mp hr').2]
  have hcoef : A / (2*κ) ≤ r + 1/2 - center P g t := by
    have hc' := (abs_le.mp (h.center_close.trans (hε.trans hηa))).2
    have he : A / κ = 2 * (A / (2*κ)) := by field_simp
    linarith only [hc', he, hr.1]
  have hl := left_lower h.good hR hnear (window d hK' hk' hη hc _)
  have herr := error_lower (r := r) h (by linarith) (E := 12 * (K / (√κ)^3))
    (by positivity) (fun p hp => discrepancy_bound law d hk
      (Moment.restrict h.good (erase_subset p P)) hr' hηb (herase p hp) (h.cost p hp))
  rw [identity h.good]
  exact (balance hK' hk' hD).trans (add_le_add herr (mul_le_mul hcoef hl
    (by positivity) ((by positivity : 0 ≤ A / (2*κ)).trans hcoef)))

end Gain

theorem main_gain (K : ℝ) (hK : 1 ≤ K) (D : ℝ) (hD : 0 < D) :
    ∃ A κ₀ : ℝ, 1 ≤ A ∧ 4 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ (μ : Measure ℝ),
      Law κ μ → Dens K κ μ → ∃ η : ℝ, 0 < η ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ (P : Factors) (g t : ℕ → ℝ), Regular κ ε P g t →
      (∀ v : ℝ, |cdf P g t v - μ.real (Set.Iio v)| ≤ η) →
      (∀ p ∈ P, ∀ v : ℝ, |cdf (P.erase p) g t v - μ.real (Set.Iio v)| ≤ η) →
      ∀ r ∈ Set.Icc (κ-1/2+A/κ) (κ-1/2+2*A/κ),
        D / √κ ≤ ∑ p ∈ P, varWeight g p * t p *
          mean (P.erase p) g t (gain (center P g t) r (t p)) := by
  let A := 128*K*(D + 24*K) + 1
  have hK' := zero_lt_one.trans_le hK
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  refine ⟨A, max 4 (max (4*A) ((128*K)^2)), hA, le_max_left _ _, ?_⟩
  intro κ hκ μ law d
  obtain ⟨hk, hκ'⟩ := max_le_iff.mp hκ
  obtain ⟨ha, hs⟩ := max_le_iff.mp hκ'
  have hk' : 0 < κ := by linarith
  have hA' := zero_lt_one.trans_le hA
  let η := min (1/8) (min (A/(2*κ)) (K/(√κ)^3))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η, hη, fun ε _ hε P g t h hc he r hr => ?_⟩
  exact Gain.estimate hK hk hA (le_add_of_nonneg_right zero_le_one) ha hs law d
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hε h hc he hr

end LargeSieve
