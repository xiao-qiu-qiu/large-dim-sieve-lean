import RatioTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! One-sided five-node interpolation on the side with less probability mass. -/

namespace LargeSieve.Ratio
open MeasureTheory Real Set Filter
open scoped Topology

/-- The constant term has been subtracted using the node at zero. -/
private lemma five_nodes {a b c e M : ℝ}
    (h : ∀ j : ℝ, 1 ≤ j → j ≤ 4 →
      |a * j + b / 2 * j ^ 2 + c * j ^ 3 + e * j ^ 4| ≤ M) :
    |a| ≤ 24 * M ∧ |b| ≤ 24 * M := by
  have h1 := abs_le.mp (h 1 le_rfl (by norm_num))
  have h2 := abs_le.mp (h 2 (by norm_num) (by norm_num))
  have h3 := abs_le.mp (h 3 (by norm_num) (by norm_num))
  have h4 := abs_le.mp (h 4 (by norm_num) le_rfl)
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

variable {K κ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma cdf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iio x) ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans (probReal_univ.le)

private lemma choose_step (μ : Measure ℝ) [IsProbabilityMeasure μ] (x r : ℝ) (hr : 0 ≤ r) :
    ∃ h : ℝ, |h| = r ∧ ∀ j : ℝ, 1 ≤ j →
      |μ.real (Iio (x + j * h)) - μ.real (Iio x)| ≤
        min (μ.real (Iio x)) (1 - μ.real (Iio x)) := by
  rcases le_total (μ.real (Iio x)) (1 - μ.real (Iio x)) with hl | hr'
  · refine ⟨-r, by rw [abs_neg, abs_of_nonneg hr], fun j hj => ?_⟩
    have hle : x + j * -r ≤ x := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hj) (neg_nonpos.mpr hr))
    have hm := measureReal_mono (μ := μ) (Iio_subset_Iio hle)
    rw [min_eq_left hl, abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
    exact sub_le_self _ measureReal_nonneg
  refine ⟨r, abs_of_nonneg hr, fun j hj => ?_⟩
  have hle : x ≤ x + j * r := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hj) hr)
  have hm := measureReal_mono (μ := μ) (Iio_subset_Iio hle)
  rw [min_eq_right hr', abs_of_nonneg (sub_nonneg.mpr hm)]
  exact sub_le_sub (cdf_le_one μ _) le_rfl

noncomputable def coeffBound (K : ℝ) := 24 * (1 + 1024 * K)

private lemma interpolate_pos (hK : 1 ≤ K) (hk : 1 ≤ κ) (d : Dens K κ μ)
    (x t : ℝ) (ht : 0 < t)
    (hq : min (μ.real (Iio x)) (1 - μ.real (Iio x)) ≤ t ^ 5) :
    |d.p x| * √κ ≤ coeffBound K * t ^ 4 ∧
      |d.p1 x| * (√κ) ^ 2 ≤ coeffBound K * t ^ 3 := by
  have hr := sqrt_pos.mpr (zero_lt_one.trans_le hk)
  have hK0 := zero_lt_one.trans_le hK
  obtain ⟨h, hh, hc⟩ := choose_step μ x (√κ * t) (by positivity)
  have hnodes (j : ℝ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
      |d.p x * h * j + (d.p1 x * h ^ 2) / 2 * j ^ 2 +
        (d.p2 x / 6 * h ^ 3) * j ^ 3 + (d.p3 x / 24 * h ^ 4) * j ^ 4| ≤
        (1 + 1024 * K) * t ^ 5 := by
    have hrem : K / (√κ) ^ 5 * |j * h| ^ 5 ≤ 1024 * K * t ^ 5 := by
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans hj), hh]
      calc
        _ ≤ K / (√κ) ^ 5 * (4 * (√κ * t)) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (mul_nonneg (zero_le_one.trans hj) (by positivity))
            (mul_le_mul_of_nonneg_right hj4 (by positivity)) 5) (by positivity)
        _ = _ := by field_simp; ring
    have he := abs_le.mp ((cdf_taylor d x (j * h)).trans hrem)
    have hd := abs_le.mp ((hc j hj).trans hq)
    rw [abs_le]
    constructor <;> linarith only [he.1, he.2, hd.1, hd.2]
  obtain ⟨ha, hb⟩ := five_nodes hnodes
  rw [abs_mul, hh] at ha
  rw [abs_mul, abs_pow, hh] at hb
  unfold coeffBound
  constructor
  · apply le_of_mul_le_mul_right _ ht
    linarith only [ha]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    linarith only [hb]

/-- Pass to the optimal step from above, also when the smaller mass vanishes. -/
theorem interpolate (hK : 1 ≤ K) (hk : 1 ≤ κ) (d : Dens K κ μ) (x t : ℝ)
    (ht : 0 ≤ t) (hq : min (μ.real (Iio x)) (1 - μ.real (Iio x)) ≤ t ^ 5) :
    |d.p x| * √κ ≤ coeffBound K * t ^ 4 ∧
      |d.p1 x| * (√κ) ^ 2 ≤ coeffBound K * t ^ 3 := by
  have hlim : Tendsto (fun y : ℝ => y) (𝓝[>] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h : ∀ᶠ y in 𝓝[>] t, |d.p x| * √κ ≤ coeffBound K * y ^ 4 ∧
      |d.p1 x| * (√κ) ^ 2 ≤ coeffBound K * y ^ 3 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hty : t < y := hy
    exact interpolate_pos hK hk d x y (ht.trans_lt hty)
      (hq.trans (pow_le_pow_left₀ ht hty.le _))
  exact ⟨ge_of_tendsto ((hlim.pow 4).const_mul _) (h.mono fun _ hy => hy.1),
    ge_of_tendsto ((hlim.pow 3).const_mul _) (h.mono fun _ hy => hy.2)⟩

end LargeSieve.Ratio
