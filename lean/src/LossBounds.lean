import LocalCharge
import GainDensity
import Tail

/-! The constants below are uniform in the dimension, the cutoff and the sample. -/
namespace LargeSieve.Loss
open Finset Real MeasureTheory
noncomputable section
variable {P : Factors} {g t : ℕ → ℝ} {p : ℕ} {κ ε η K C H u : ℝ}
    {μ : Measure ℝ} {d : Dens K κ μ}

lemma windows (d : Dens K κ μ)
    (hc : ∀ x : ℝ, |cdf P g t x - μ.real (Set.Iio x)| ≤ η) :
    ∀ a b : ℝ, a ≤ b → cdf P g t b - cdf P g t a ≤ K / √κ * (b-a) + 2*η := by
  intro a b hab
  have hh := Gain.cdf_lipschitz d a b
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  linarith only [(abs_le.mp (hc b)).2, (abs_le.mp (hc a)).1, (abs_le.mp hh).2]

def costBound (K C H : ℝ) := 10*K + 36*C*exp 1*H + 40

lemma bound_base (K : ℝ) (hC : 1 ≤ C) (hH : 1 ≤ H) :
    10*K ≤ costBound K C H := by
  have hc := zero_lt_one.trans_le hC
  have hh := zero_lt_one.trans_le hH
  unfold costBound
  linarith only [show 0 < 36*C*exp 1*H by positivity]

lemma medium_absorb (hk : 4 ≤ κ) (hu : 0 < u) (hu' : u ≤ 1)
    (hs : u < 1/√κ) (hη : 0 ≤ η) (he : η ≤ u/κ)
    (hK : 1 ≤ K) (hC : 1 ≤ C) (hH : 1 ≤ H) :
    8 * (u ^ 2 * (K / √κ + 2*η) + C * exp 1 / κ * (H * u)) + 18*η ≤
      costBound K C H * (u/κ) := by
  have hk₀ : 0 < κ := by linarith
  have hs₀ := sqrt_pos.mpr hk₀
  have hk' := zero_lt_one.trans_le hK
  have hc := zero_lt_one.trans_le hC
  have hh := zero_lt_one.trans_le hH
  have ha : u^2 * (K / √κ) ≤ K * (u/κ) := by
    calc
      _ = u * (K * u / √κ) := by ring
      _ ≤ (1/√κ) * (K * u / √κ) := mul_le_mul_of_nonneg_right hs.le (by positivity)
      _ = _ := by rw [div_mul_div_comm, mul_self_sqrt hk₀.le]; ring
  have hb : u^2 * η ≤ η := mul_le_of_le_one_left hη (pow_le_one₀ hu.le hu')
  rw [show C * exp 1 / κ * (H * u) = C * exp 1 * H * (u/κ) by ring]
  unfold costBound
  linarith only [ha,hb,he,show 0 < C * exp 1 * H * (u/κ) by positivity,
    show 0 < K * (u/κ) by positivity, show 0 < u/κ by positivity]

lemma high_absorb (hk : 4 ≤ κ) (hu : 0 < u) (hu' : u ≤ 1)
    (he : η ≤ 1/κ^2) (hK : 1 ≤ K) :
    36*C*exp 1*H / (κ^2 * u) + 18*η ≤ costBound K C H / (κ^2 * u) := by
  have hk₀ : 0 < κ := by linarith
  have hη := (le_div_iff₀ (sq_pos_of_pos hk₀)).mp he
  have hb := mul_le_mul_of_nonneg_right hη hu.le
  rw [add_comm, ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ (by positivity)]
  unfold costBound
  linarith only [hb,hu',hK]

def SmoothTail (K H : ℝ) : Prop :=
  ∀ {κ ε η : ℝ} {P : Factors} {g t : ℕ → ℝ} {p : ℕ},
    4 ≤ κ → 0 ≤ η → η ≤ 1/κ → Regular κ ε P g t → ε ≤ 1/8 → p ∈ P → 1/κ ≤ t p →
    (∀ a b : ℝ, a ≤ b → cdf (P.erase p) g t b - cdf (P.erase p) g t a ≤
      K / √κ * (b-a) + 2*η) →
    ∀ r : ℝ, mean (later P p) g t (fun x => envelope κ ((r-x)/t p)) ≤ H * t p

theorem charges [IsFiniteMeasure μ] (hK : 1 ≤ K) (hH : 1 ≤ H) (tail : SmoothTail K H)
    (hR : RatioBound C K κ d) (hk : 4 ≤ κ) (h : Regular κ ε P g t) (he : ε ≤ 1/8)
    (hp : p ∈ P) (hu : 1/κ ≤ t p) (hη : 0 ≤ η) (hη' : η ≤ 1/κ^2)
    (hc : ∀ v : ℝ, |cdf (P.erase p) g t v - μ.real (Set.Iio v)| ≤ η)
    (ha : ∀ v : ℝ, |cdf (earlier P p) g t v - μ.real (Set.Iio (v/t p))| ≤ η)
    (r : ℝ) :
    (t p < 1/√κ → charge P g t r p ≤ costBound K C H * (t p / κ)) ∧
    (1/√κ ≤ t p → charge P g t r p ≤ costBound K C H / (κ^2 * t p)) := by
  have hk₀ : 0 < κ := by linarith
  have hk₁ : 1 ≤ κ := by linarith
  have hu₀ := (h.cost p hp).1
  have hu₁ := (h.cost p hp).2.le
  have hηu : η ≤ t p / κ := hη'.trans (by rw [sq, ← div_div]; gcongr)
  have hη₁ := hηu.trans (div_le_div_of_nonneg_right hu₁ hk₀.le)
  have hw := windows d hc
  have ht := tail hk hη hη₁ h he hp hu hw r
  constructor
  · intro hs
    exact (medium_mean hR hk₁ h.good hu₀ hu₁ hη ha r ht hw hK).trans
      (medium_absorb hk hu₀ hu₁ hs hη hηu hK hR.pos hH)
  · intro hs
    exact (large_mean hR hk₁ h.good hu₀ hu₁ ((div_le_iff₀ (sqrt_pos.mpr hk₀)).mp hs)
      hη ha r ht).trans (high_absorb hk hu₀ hu₁ hη' hK)

end
end LargeSieve.Loss
