import LocalTaylor

/-! The two pointwise bounds use the same integrable exponential envelope. -/
namespace LargeSieve.Loss
open Real Finset MeasureTheory Moment
noncomputable section

variable {P : Factors} {g t : ℕ → ℝ} {κ u y C η K : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] {d : Dens K κ μ}

lemma high (hR : RatioBound C K κ d) (hk : 1 ≤ κ) (hg : Good P g)
    (hu : 0 < u) (hu' : u ≤ 1) (hs : 1 ≤ u * √κ) (hη : 0 ≤ η)
    (hc : ∀ x : ℝ, |cdf P g t x - μ.real (Set.Iio (x/u))| ≤ η) (y : ℝ) :
    defect P g t u y ≤ (36 * C * exp 1 / (κ^2*u^2)) * envelope κ (y/u) + 18*η := by
  let F := cdf P g t (y+(1-u)/2)
  let W := C / κ^2 * (exp 1 * envelope κ (y/u))
  have hF : 0 ≤ F := (cdf_bounds hg t _).1
  have hC := zero_lt_one.trans_le hR.pos
  have hW : 0 ≤ W := by unfold W envelope; positivity
  have ha := affine_local hg hu hu' (by positivity) hη (large_affine hR hk hu hu' hs hc y)
  have hb : (3*u*(√(W*(F+η))/u^2))^2 ≤ (9*W/u^2)*(F+η) := by
    rw [mul_pow, div_pow, sq_sqrt (mul_nonneg hW (add_nonneg hF hη))]
    exact le_of_eq (by field_simp; ring)
  refine (ratio_stable hF hη (by positivity) (linear hg t hu hu' y) ha hb).trans_eq ?_
  unfold W
  ring

private lemma medium_algebra {x F W b : ℝ}
    (hF : 0 ≤ F) (hη : 0 ≤ η) (hW : 0 ≤ W) (hb : 0 ≤ b) (hb' : b ≤ F)
    (hx : |x| ≤ 3*F) (h : |x| ≤ u*b + √(W * (F+η)) + 2*η) :
    x^2 / F ≤ 8*(u^2*b + W) + 18*η := by
  refine ratio_stable hF hη (by positivity) hx
    (a := u*b + √(W * (F+η))) (E := 2*(u^2*b + W)) (by linarith) ?_ |>.trans_eq ?_
  · have hs := sq_nonneg (u*b - √(W*(F+η)))
    have hh := mul_le_mul_of_nonneg_left (hb'.trans (le_add_of_nonneg_right hη))
      (mul_nonneg (sq_nonneg u) hb)
    have he := sq_sqrt (mul_nonneg hW (add_nonneg hF hη))
    linarith only [hs, hh, he]
  · ring

lemma medium (hR : RatioBound C K κ d) (hk : 1 ≤ κ) (hg : Good P g)
    (hu : 0 < u) (hu' : u ≤ 1) (hη : 0 ≤ η)
    (hc : ∀ x : ℝ, |cdf P g t x - μ.real (Set.Iio (x/u))| ≤ η) (y : ℝ) :
    defect P g t u y ≤
      8*(u^2*(cdf P g t (y+(1-u)/2) - cdf P g t (y-u)) +
         (C * exp 1 / κ) * envelope κ (y/u)) + 18*η := by
  have hC := zero_lt_one.trans_le hR.pos
  rw [show C * exp 1 / κ * envelope κ (y/u) = C/κ * (exp 1 * envelope κ (y/u)) by ring]
  refine medium_algebra (cdf_bounds hg t _).1 hη (by unfold envelope; positivity)
    (sub_nonneg.mpr (cdf_mono hg t (by linarith)))
    (sub_le_self _ (cdf_bounds hg t _).1) (linear hg t hu hu' y) ?_
  rw [add_assoc]
  exact (step_bound hg t hu hu' y).trans
    (add_le_add_right (medium_increment hR hk hu hu' hc y) _)

variable {p : ℕ} {H : ℝ}

lemma average_step (hg : Good P g) (p : ℕ) (t : ℕ → ℝ) (r h : ℝ) :
    mean (later P p) g t (fun x => cdf (earlier P p) g t (r-x+h)) =
      cdf (P.erase p) g t (r+h) := by
  rw [cdf, split_at hg]
  unfold cdf
  congr 1
  funext x
  congr 1
  funext y
  split_ifs <;> linarith

lemma large_mean (hR : RatioBound C K κ d) (hk : 1 ≤ κ) (hg : Good P g)
    (hu : 0 < t p) (hu' : t p ≤ 1) (hs : 1 ≤ t p * √κ) (hη : 0 ≤ η)
    (hc : ∀ x : ℝ, |cdf (earlier P p) g t x - μ.real (Set.Iio (x/t p))| ≤ η)
    (r : ℝ)
    (htail : mean (later P p) g t (fun x => envelope κ ((r-x)/t p)) ≤ H * t p) :
    charge P g t r p ≤ (36 * C * exp 1 * H) / (κ^2 * t p) + 18*η := by
  have hA : Good (earlier P p) g := restrict hg (filter_subset _ _)
  have hB : Good (later P p) g := restrict hg (filter_subset _ _)
  have hC := zero_lt_one.trans_le hR.pos
  unfold charge
  refine (mono hB (fun x => high hR hk hA hu hu' hs hη hc (r-x))).trans ?_
  rw [add, scale, const hB]
  refine add_le_add_left ((mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq ?_) _
  field_simp

lemma medium_mean (hR : RatioBound C K κ d) (hk : 1 ≤ κ) (hg : Good P g)
    (hu : 0 < t p) (hu' : t p ≤ 1) (hη : 0 ≤ η)
    (hc : ∀ x : ℝ, |cdf (earlier P p) g t x - μ.real (Set.Iio (x/t p))| ≤ η)
    (r : ℝ)
    (htail : mean (later P p) g t (fun x => envelope κ ((r-x)/t p)) ≤ H * t p)
    (hw : ∀ a b : ℝ, a ≤ b → cdf (P.erase p) g t b - cdf (P.erase p) g t a ≤
        K / √κ * (b-a) + 2*η) (hK : 1 ≤ K) :
    charge P g t r p ≤ 8 * (t p ^ 2 * (K / √κ + 2*η) +
        C * exp 1 / κ * (H * t p)) + 18*η := by
  have hA : Good (earlier P p) g := restrict hg (filter_subset _ _)
  have hB : Good (later P p) g := restrict hg (filter_subset _ _)
  have hC := zero_lt_one.trans_le hR.pos
  unfold charge
  refine (mono hB (fun x => medium hR hk hA hu hu' hη hc (r-x))).trans ?_
  rw [add, scale, const hB, add, scale, scale, sub, average_step hg]
  simp only [sub_eq_add_neg (r-_) (t p)]
  rw [average_step hg]
  refine add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (mul_le_mul_of_nonneg_left htail
      (by positivity))) (by norm_num)) _
  refine (hw (r + -t p) (r+(1-t p)/2) (by linarith)).trans ?_
  have hK' := zero_lt_one.trans_le hK
  exact add_le_add_left (mul_le_of_le_one_right (by positivity) (by linarith)) _

end
end LargeSieve.Loss
