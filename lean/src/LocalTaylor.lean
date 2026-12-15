import LocalError

namespace LargeSieve.Loss
open Real Finset MeasureTheory Moment
noncomputable section

variable {P : Factors} {g t : ℕ → ℝ} {κ u y C η K : ℝ} {μ : Measure ℝ}
    {d : Dens K κ μ}

lemma lipschitz {f f' : ℝ → ℝ} {a b x y B : ℝ}
    (hd : ∀ v, HasDerivAt f (f' v) v) (hb : ∀ v ∈ Set.Icc a b, |f' v| ≤ B)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |f y - f x| ≤ B * |y-x| := by
  simpa only [norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := f') (fun v _ => (hd v).hasDerivWithinAt)
    (fun v hv => by rw [norm_eq_abs]; exact hb v hv) hx hy

lemma shift (u v : ℝ) : (y+v)/u - y/u = v/u := by
  rw [← sub_div, add_sub_cancel_left]

lemma move_unit (hu : 0 < u) (hv : 0 ≤ (1-u)/2) (hs : 1 ≤ u * √κ)
    {z : ℝ} (hz : z ∈ Set.Icc ((y-u)/u) ((y+(1-u)/2)/u)) :
    |z - y/u| ≤ 1/u ∧ |z - y/u| ≤ √κ := by
  have hu1 : u ≤ 1 := by linarith
  have hh : |z-y/u| ≤ 1/u := by
    rw [abs_le]
    constructor
    · apply le_trans _ (sub_le_sub_right hz.1 _)
      rw [← sub_div, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hu.le
    · apply le_trans (sub_le_sub_right hz.2 _) _
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hu.le
  exact ⟨hh,hh.trans ((div_le_iff₀ hu).mpr (by linarith))⟩

lemma large_affine [IsFiniteMeasure μ] (hR : RatioBound C K κ d) (hk : 1 ≤ κ) (hu : 0 < u)
    (hu' : u ≤ 1) (hs : 1 ≤ u * √κ)
    (hc : ∀ x : ℝ, |cdf P g t x - μ.real (Set.Iio (x/u))| ≤ η)
    (y : ℝ) :
    let F := cdf P g t (y+(1-u)/2)
    let E := √(C / κ^2 * (exp 1 * envelope κ (y/u)) * (F+η))
    ∀ v ∈ Set.Icc (-u) ((1-u)/2),
      |cdf P g t (y+v) - (μ.real (Set.Iio (y/u)) + d.p (y/u)/u*v)| ≤
        E / u^2 * |v| + η := by
  intro F E
  let I := Set.Icc ((y-u)/u) ((y+(1-u)/2)/u)
  have hC : 0 < C := zero_lt_one.trans_le hR.pos
  have hin (v : ℝ) (hv : v ∈ Set.Icc (-u) ((1-u)/2)) : (y+v)/u ∈ I :=
    ⟨div_le_div_of_nonneg_right (by linarith [hv.1]) hu.le,
      div_le_div_of_nonneg_right (by linarith [hv.2]) hu.le⟩
  have h0 : y/u ∈ I := by simpa using hin 0 ⟨by linarith, by linarith⟩
  have hb (z : ℝ) (hz : z ∈ I) : |d.p1 z| ≤ E := by
    have he := envelope_move hk (move_unit hu (by linarith) hs hz).2
    have hm : μ.real (Set.Iio z) ≤ F + η := by
      refine (measureReal_mono (Set.Iio_subset_Iio hz.2)).trans ?_
      unfold F
      linarith only [(abs_le.mp (hc (y+(1-u)/2))).1]
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    refine (hR.second z).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hm
      measureReal_nonneg (by unfold envelope; positivity)
  have hp (z : ℝ) (hz : z ∈ I) : |d.p z - d.p (y/u)| ≤ E * (1/u) :=
    (lipschitz d.deriv hb h0 hz).trans
      (mul_le_mul_of_nonneg_left (move_unit hu (by linarith) hs hz).1 (sqrt_nonneg _))
  let G := fun x => μ.real (Set.Iio x) - d.p (y/u) * x
  have hd (x : ℝ) : HasDerivAt G (d.p x - d.p (y/u)) x := by
    have hh := (d.cdf_deriv x).sub ((hasDerivAt_id' x).const_mul (d.p (y/u)))
    rw [mul_one] at hh
    exact hh
  intro v hv
  have hx := lipschitz hd hp h0 (hin v hv)
  rw [shift, abs_div, abs_of_pos hu] at hx
  refine (abs_sub_le _ (μ.real (Set.Iio ((y+v)/u))) _).trans ?_
  rw [add_comm _ η]
  refine add_le_add (hc _) ?_
  convert hx using 1
  · unfold G
    congr 1
    ring
  · ring

lemma medium_increment [IsFiniteMeasure μ] (hR : RatioBound C K κ d) (hk : 1 ≤ κ)
    (hu : 0 < u) (hu' : u ≤ 1)
    (hc : ∀ x : ℝ, |cdf P g t x - μ.real (Set.Iio (x/u))| ≤ η)
    (y : ℝ) :
    cdf P g t y - cdf P g t (y-u) ≤
      √(C / κ * (exp 1 * envelope κ (y/u)) * (cdf P g t (y+(1-u)/2)+η)) + 2*η := by
  let E := √(C / κ * (exp 1 * envelope κ (y/u)) * (cdf P g t (y+(1-u)/2)+η))
  have hC : 0 < C := zero_lt_one.trans_le hR.pos
  have hdiff : y/u - (y-u)/u = 1 := by field_simp; ring
  have hb (z : ℝ) (hz : z ∈ Set.Icc ((y-u)/u) (y/u)) : |d.p z| ≤ E := by
    have hz' : |z-y/u| ≤ √κ := by
      have hs : 1 ≤ √κ := Real.one_le_sqrt.mpr hk
      rw [abs_le]
      constructor <;> linarith only [hz.1,hz.2,hs,hdiff]
    have he := envelope_move hk hz'
    have hm : μ.real (Set.Iio z) ≤ cdf P g t (y+(1-u)/2) + η := by
      have hz₂ : z ≤ (y+(1-u)/2)/u :=
        hz.2.trans (div_le_div_of_nonneg_right (by linarith) hu.le)
      refine (measureReal_mono (Set.Iio_subset_Iio hz₂)).trans ?_
      linarith only [(abs_le.mp (hc (y+(1-u)/2))).1]
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact (hR.first z).trans (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hm
      measureReal_nonneg (by unfold envelope; positivity))
  have ha : (y-u)/u ≤ y/u := by linarith only [hdiff]
  have hl := lipschitz d.cdf_deriv hb (Set.left_mem_Icc.mpr ha) (Set.right_mem_Icc.mpr ha)
  rw [hdiff, abs_one, mul_one] at hl
  change _ ≤ E + 2*η
  linarith only [(abs_le.mp (hc y)).2,(abs_le.mp (hc (y-u))).1,(abs_le.mp hl).2]

end
end LargeSieve.Loss
