import Proj
import Covariance
import Prefix

/-! From a positive finite first-hit main term to the regular lower sieve. -/

namespace LargeSieve
open Finset Real

private lemma sq_mean_le_mean_sq {P : Factors} {g : ℕ → ℝ} (hg : Good P g)
    (t : ℕ → ℝ) (f : ℝ → ℝ) :
    mean P g t f ^ 2 ≤ mean P g t (fun x => f x ^ 2) := by
  let m := mean P g t f
  have h := Moment.mono (t := t) hg (f := fun x => 2 * m * f x - m ^ 2)
    (k := fun x => f x ^ 2) (fun x => by nlinarith [sq_nonneg (f x - m)])
  rw [Moment.sub, Moment.scale, Moment.const hg] at h
  unfold m at h
  linarith

private lemma projection_mean_bound {κ ε r : ℝ} {P : Factors} {g t : ℕ → ℝ}
    (h : Regular κ ε P g t) (hk : 4 ≤ κ) (he : ε ≤ 1/8)
    (hl : κ ≤ r + 1/2) (hu : r + 1/2 ≤ κ + 1/2) :
    mean P g t (fun x => L (r - x)) ^ 2 ≤ 3 * κ := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h.center_close
  have hshift : (r + 1/2 - center P g t)^2 ≤ 1 := by
    have hs : |r + 1/2 - center P g t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  calc
    _ ≤ mean P g t (fun x => L (r - x) ^ 2) := sq_mean_le_mean_sq h.good t _
    _ ≤ mean P g t (fun x => 2 * (center P g t - x)^2 + 2) := by
      apply Moment.mono h.good
      intro x
      unfold L
      split
      · nlinarith only [hshift, sq_nonneg ((center P g t - x) - (r + 1/2 - center P g t))]
      · nlinarith only [sq_nonneg (center P g t - x)]
    _ ≤ 3 * κ := by
      rw [Moment.add, Moment.scale, Moment.const h.good]
      linarith only [Moment.variance_le h.good h.cost, hhi, he, hk]

/-- A single good radius for each regular system suffices. The remainder
tolerance is chosen uniformly over the whole interval of admissible radii. -/
theorem regular_lower_of_phi {κ A ε : ℝ} (hk : 4 ≤ κ) (hA : 1 ≤ A) (hA' : 4*A ≤ κ)
    (he : 0 < ε) (he' : ε ≤ 1/8)
    (hpos : ∀ (P : Factors) (g t : ℕ → ℝ), Regular κ ε P g t →
      ∃ r ∈ Set.Icc (κ-1/2+A/κ) (κ-1/2+2*A/κ), 10 / √κ ≤ phi P g t r) :
    RegularLower κ (level κ (4*A)) (κ ^ (-(3/2 : ℝ))) := by
  have hk0 : 0 < κ := by linarith
  have hs := sqrt_pos.mpr hk0
  let η := (1 / √κ) / (κ + 1/2)^2
  have hη : 0 < η := by unfold η; positivity
  refine ⟨ε, η, he, hη, ?_⟩
  intro P g t h Ω a w hits X hw hX herr
  obtain ⟨r, ⟨hl, hu⟩, hp⟩ := hpos P g t h
  have hlo : κ ≤ r + 1/2 := by linarith [div_nonneg (show 0 ≤ A by linarith) hk0.le]
  have hhi : r + 1/2 ≤ κ + 1/2 := by
    have ha : 2*A/κ ≤ 1/2 := (div_le_iff₀ hk0).mpr (by linarith)
    linarith
  have hr : 1 < r := by linarith
  have hlevel : 2*r+1 ≤ level κ (4*A) := by
    unfold level
    simp only [div_eq_mul_inv] at hu ⊢
    linarith only [hu]
  let R := fun d => intersectionMass a w hits d - X * density g d
  have hsub : budget P t (2*r+1) ⊆ budget P t (level κ (4*A)) := by
    intro d hd
    obtain ⟨hd', hd''⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd', hd''.trans_le hlevel⟩
  have hrem : remainder (budget P t (2*r+1)) R ≤ η * (X * V P g) :=
    le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) herr
  have hN := mul_pos hX (Projection.V_pos h.good)
  have heR : (r + 1/2)^2 * remainder (budget P t (2*r+1)) R ≤
      (1 / √κ) * (X * V P g) := by
    calc
      _ ≤ (κ + 1/2)^2 * (η * (X * V P g)) :=
        (mul_le_mul_of_nonneg_left hrem (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hhi 2)
            (mul_pos hη hN).le)
      _ = _ := by
        rw [← mul_assoc, show (κ + 1/2)^2 * η = 1 / √κ from
          mul_div_cancel₀ _ (by positivity)]
  have hsurv : 0 ≤ survivors a w hits P := by
    unfold survivors
    exact sum_nonneg fun x hx => ite_nonneg (hw x hx) le_rfl
  have hproj := finite_projection h.good (fun p hmem => ⟨(h.cost p hmem).1,
    (h.cost p hmem).2.le⟩) hr a w hits X hw
  have hmain := (mul_le_mul_of_nonneg_left hp hN.le).trans (hproj.trans
    (add_le_add (mul_le_mul_of_nonneg_right (projection_mean_bound h hk he' hlo hhi) hsurv) heR))
  apply le_of_mul_le_mul_left _ (show 0 < 3 * κ by positivity)
  have hrho : κ ^ (-(3/2 : ℝ)) = (κ * √κ)⁻¹ := by
    rw [rpow_neg hk0.le, show (3/2 : ℝ) = 1 + 1/2 by norm_num, rpow_add hk0,
      rpow_one, ← sqrt_eq_rpow]
  rw [hrho, ← mul_assoc, show 3 * κ * (κ * √κ)⁻¹ = 3 / √κ by field_simp]
  have hv := div_pos hN hs
  simp only [div_eq_mul_inv] at hmain hv ⊢
  linarith only [hmain, hv]

end LargeSieve
