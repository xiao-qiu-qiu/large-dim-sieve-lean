import LawUniform

/-! Uniform approximation for deletions and rescaled initial segments, including tied costs. -/

namespace LargeSieve
open Finset MeasureTheory

variable {κ ε : ℝ} {P : Factors} {g t : ℕ → ℝ} {p : ℕ}

private lemma cdf_add_labels {A B : Factors} (hg : Good (A ∪ B) g) (hd : Disjoint A B)
    (t : ℕ → ℝ) (v : ℝ) :
    |cdf (A ∪ B) g t v - cdf B g t v| ≤ ∑ q ∈ A, g q := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q A hq ih =>
    obtain ⟨hn, hd⟩ := disjoint_insert_left.mp hd
    rw [insert_union] at hg ⊢
    obtain ⟨hq0, hq1⟩ := hg q (mem_insert_self _ _)
    have hg' := Moment.restrict hg (subset_insert _ _)
    rw [sum_insert hq]
    refine (abs_sub_le _ (cdf (A ∪ B) g t v) _).trans (add_le_add ?_ (ih hg' hd))
    let f := fun x : ℝ => if t q + x < v then (1 : ℝ) else 0
    have h₀ : 0 ≤ mean (A ∪ B) g t f := Moment.nonneg hg' fun x => by unfold f; split <;> norm_num
    have h₁ : mean (A ∪ B) g t f ≤ 1 := Moment.bound hg' fun x => by unfold f; split <;> norm_num
    have hc := Moment.cdf_bounds hg' t v
    have he : cdf (insert q (A ∪ B)) g t v =
        (1 - g q) * cdf (A ∪ B) g t v + g q * mean (A ∪ B) g t f :=
      Moment.insert_mean (notMem_union.mpr ⟨hq, hn⟩) hq1 t (fun x => if x < v then 1 else 0)
    rw [he, show ∀ a b c : ℝ, (1-a)*b + a*c - b = a*(c-b) by intros; ring,
      abs_mul, abs_of_nonneg hq0]
    exact mul_le_of_le_one_right hq0 (abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩)

private lemma scaled_prefix (h : Regular κ ε P g t) (hp : p ∈ P) :
    Regular κ (ε / t p) (P.filter fun q => t q < t p) g (fun q => t q / t p) := by
  obtain ⟨hp0, hp1⟩ := h.cost p hp
  refine ⟨Moment.restrict h.good (filter_subset _ _), ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hq, hlt⟩ := mem_filter.mp hq
    exact ⟨div_pos (h.cost q hq).1 hp0, (div_lt_one hp0).mpr hlt⟩
  · intro i hi j hj hij
    exact div_le_div_of_nonneg_right (h.sorted i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij) hp0.le
  intro x hx
  have hxt : x * t p ≤ t p := mul_le_of_le_one_left hp0.le hx.2
  have hf : (P.filter fun q => t q < t p).filter (fun q => t q / t p < x) =
      P.filter (fun q => t q < x * t p) := by
    ext q
    simp only [mem_filter, div_lt_iff₀ hp0]
    exact ⟨fun hq => ⟨hq.1.1, hq.2⟩, fun hq => ⟨⟨hq.1, hq.2.trans_le hxt⟩, hq.2⟩⟩
  have hd := h.discrepancy (x * t p) ⟨mul_nonneg hx.1 hp0.le, hxt.trans hp1.le⟩
  rw [hf]
  have he : κ * x = κ * (x * t p) / t p := by field_simp
  simp only [← mul_div_assoc, ← sum_div, he, ← sub_div, abs_div, abs_of_pos hp0]
  exact div_le_div_of_nonneg_right hd hp0.le

private lemma cdf_cost_scale (A : Factors) (g t : ℕ → ℝ) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    cdf A g (fun q => t q / u) (v / u) = cdf A g t v := by
  unfold cdf mean
  refine sum_congr rfl fun d _ => ?_
  have hs : size (fun q => t q / u) d = size t d / u := (sum_div d t u).symm
  simp only [hs]
  by_cases h : size t d < v
  · rw [ite_eq_left ((div_lt_div_iff_of_pos_right hu).mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt (div_lt_div_iff_of_pos_right hu).mp h), ite_eq_right h]

/-- The gap between a strict cost cutoff and the label cutoff consists of ties. -/
private lemma tied_cost_error (h : Regular κ ε P g t) (hp : p ∈ P) (v : ℝ) :
    |cdf (earlier P p) g t v - cdf (P.filter fun q => t q < t p) g t v| ≤ 2*ε / t p := by
  let B := P.filter fun q => t q < t p
  let A := earlier P p
  have hBA : B ⊆ A := by
    intro q hq
    obtain ⟨hq, ht⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hq, ?_⟩
    rcases lt_trichotomy q p with hl | rfl | hl
    · exact hl
    · exact (lt_irrefl _ ht).elim
    · exact (ht.not_ge (h.sorted p hp q hq hl)).elim
  have hAC : A ⊆ P.filter (fun q => t q ≤ t p) := by
    intro q hq
    obtain ⟨hq, hl⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq, h.sorted q hq p hp hl⟩
  have hg : Good (A \ B ∪ B) g := by
    rw [sdiff_union_of_subset hBA]
    exact Moment.restrict h.good (filter_subset _ _)
  have hc := cdf_add_labels hg disjoint_sdiff.symm t v
  rw [sdiff_union_of_subset hBA] at hc
  refine hc.trans ((le_div_iff₀ (h.cost _ hp).1).mpr ?_)
  have hx : t p ∈ Set.Icc (0 : ℝ) 1 := ⟨(h.cost _ hp).1.le, (h.cost _ hp).2.le⟩
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun q => g q * t q) hAC
    (fun _ hq _ => h.mass (mem_filter.mp hq).1)).trans (h.weak_prefix _ hx)
  rw [sum_mul]
  calc
    _ = ∑ q ∈ A \ B, g q * t q := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨hqA, hqB⟩ := mem_sdiff.mp hq
      obtain ⟨hqP, hle⟩ := mem_filter.mp (hAC hqA)
      have he : t q = t p := le_antisymm hle (le_of_not_gt fun hl => hqB (mem_filter.mpr ⟨hqP, hl⟩))
      rw [he]
    _ ≤ 2 * ε := by
      rw [sum_sdiff_eq_sub hBA]
      have hl : -ε ≤ (∑ q ∈ B, g q * t q) - κ * t p := (abs_le.mp (h.discrepancy _ hx)).1
      linarith only [hsum, hl]

theorem Law.uniform_marked {κ : ℝ} {μ : Measure ℝ} (h : Law κ μ) (hk : 1 ≤ κ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (P : Factors) (g t : ℕ → ℝ), Regular κ ε P g t →
      (∀ v : ℝ, |cdf P g t v - μ.real (Set.Iio v)| ≤ η) ∧
      ∀ p ∈ P, (∀ v : ℝ, |cdf (P.erase p) g t v - μ.real (Set.Iio v)| ≤ η) ∧
        (δ ≤ t p → ∀ v : ℝ, |cdf (earlier P p) g t v - μ.real (Set.Iio (v / t p))| ≤ η) := by
  obtain ⟨r, hr, approx⟩ := h.uniform_cdf hk (half_pos hη)
  let ε := min (r / 3) (min (r * δ) (η * δ / 4))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ r / 3 := min_le_left _ _
  have he₂ : ε ≤ r * δ := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : ε ≤ η * δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, he, fun P g t H => ⟨fun v =>
    (approx _ _ _ (H.enlarge (by linarith)) v).trans (half_le_self hη.le), ?_⟩⟩
  intro p hp
  refine ⟨fun v => (approx _ _ _ ((H.remove hp).enlarge (by linarith)) v).trans
    (half_le_self hη.le), ?_⟩
  intro ht v
  have hp0 := (H.cost _ hp).1
  have hscale : ε / t p ≤ r :=
    (div_le_iff₀ hp0).mpr (he₂.trans (mul_le_mul_of_nonneg_left ht hr.le))
  have htie : 2 * ε / t p ≤ η / 2 := by
    rw [div_le_iff₀ hp0]
    linarith only [he₃, mul_le_mul_of_nonneg_left ht hη.le]
  have hb := approx _ _ _ ((scaled_prefix H hp).enlarge hscale) (v / t p)
  rw [cdf_cost_scale _ _ _ hp0] at hb
  exact (abs_sub_le _ _ _).trans ((add_le_add ((tied_cost_error H hp v).trans htie) hb).trans_eq
    (add_halves η))

end LargeSieve
