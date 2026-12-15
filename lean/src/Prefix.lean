import Moment

namespace LargeSieve
open Finset Filter
open scoped Topology
noncomputable section

variable {κ ε : ℝ} {P : Factors} {g t : ℕ → ℝ} {p : ℕ}

namespace Regular

lemma center_close (h : Regular κ ε P g t) : |center P g t - κ| ≤ ε := by
  have a := h.discrepancy 1 ⟨zero_le_one, le_rfl⟩
  rwa [filter_true_of_mem (fun _ hp => (h.cost _ hp).2), mul_one] at a

lemma err_nonneg (h : Regular κ ε P g t) : 0 ≤ ε :=
  (abs_nonneg _).trans h.center_close

lemma mass (h : Regular κ ε P g t) (hp : p ∈ P) : 0 ≤ g p * t p :=
  mul_nonneg (h.good p hp).1 (h.cost p hp).1.le

lemma weak_prefix (h : Regular κ ε P g t) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ p ∈ P with t p ≤ x, g p * t p) ≤ κ * x + ε := by
  rcases hx.2.eq_or_lt with he | hl
  · subst x
    rw [filter_true_of_mem (fun _ hp => (h.cost _ hp).2.le), mul_one]
    exact sub_le_iff_le_add'.mp (abs_le.mp h.center_close).2
  have cont : Tendsto (fun z => κ*z + ε) (𝓝[>] x) (𝓝 (κ*x+ε)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt
  apply ge_of_tendsto cont
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)]
    with z hz hzy
  have hxz : x < z := hz
  have hz' : z < 1 := hzy
  have hs : P.filter (fun p => t p ≤ x) ⊆ P.filter (fun p => t p < z) :=
    fun _ h' => mem_filter.mpr ⟨(mem_filter.mp h').1, (mem_filter.mp h').2.trans_lt hxz⟩
  exact (sum_le_sum_of_subset_of_nonneg hs
    (fun _ hi _ => h.mass (mem_filter.mp hi).1)).trans
      (sub_le_iff_le_add'.mp (abs_le.mp (h.discrepancy z ⟨hx.1.trans hxz.le, hz'.le⟩)).2)

lemma atom (h : Regular κ ε P g t) (hp : p ∈ P) : g p * t p ≤ 2*ε := by
  have hx : t p ∈ Set.Icc (0 : ℝ) 1 := ⟨(h.cost _ hp).1.le, (h.cost _ hp).2.le⟩
  have hsub : insert p (P.filter fun i => t i < t p) ⊆ P.filter fun i => t i ≤ t p := by
    refine insert_subset (mem_filter.mpr ⟨hp, le_rfl⟩) ?_
    exact fun _ h' => mem_filter.mpr ⟨(mem_filter.mp h').1, (mem_filter.mp h').2.le⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun i => g i * t i) hsub
    (fun _ hi _ => h.mass (mem_filter.mp hi).1)
  rw [sum_insert (by simp)] at hsum
  linarith only [hsum, (abs_le.mp (h.discrepancy _ hx)).1, h.weak_prefix _ hx]

lemma remove (h : Regular κ ε P g t) (hp : p ∈ P) :
    Regular κ (3*ε) (P.erase p) g t := by
  refine ⟨Moment.restrict h.good (erase_subset _ _), fun _ hi => h.cost _ (mem_of_mem_erase hi),
    fun _ hi _ hj => h.sorted _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj), ?_⟩
  intro x hx
  have H := h.discrepancy x hx
  rw [filter_erase]
  by_cases hl : t p < x
  · have a := add_sum_erase (P.filter (fun i => t i < x)) (fun i => g i * t i)
      (mem_filter.mpr ⟨hp,hl⟩)
    rw [abs_le] at H ⊢
    constructor <;> linarith only [H.1,H.2,a,h.atom hp,h.mass hp,h.err_nonneg]
  rw [erase_eq_of_notMem (by simp [hl])]
  linarith only [H, h.err_nonneg]

lemma enlarge (h : Regular κ ε P g t) {δ : ℝ} (hδ : ε ≤ δ) : Regular κ δ P g t :=
  ⟨h.good, h.cost, h.sorted, fun _ hx => (h.discrepancy _ hx).trans hδ⟩

lemma variance_lower (h : Regular κ ε P g t) (he : ε ≤ 1/8) (hk : 4 ≤ κ) :
    κ/16 ≤ ∑ i ∈ P, varWeight g i * t i ^ 2 := by
  let A := P.filter fun i => t i < 1/2
  let B := P.filter fun i => ¬t i < 1/2
  have htotal : center A g t + center B g t = center P g t :=
    sum_filter_add_sum_filter_not P _ _
  have ha : center A g t ≤ κ * (1/2) + ε :=
    sub_le_iff_le_add'.mp (abs_le.mp (h.discrepancy _ ⟨by norm_num, by norm_num⟩)).2
  have hb : κ/4 ≤ center B g t := by
    linarith only [htotal, ha, (abs_le.mp h.center_close).1, he, hk]
  calc
    _ ≤ center B g t * (1/4) := by linarith
    _ ≤ ∑ i ∈ B, varWeight g i * t i ^ 2 := by
      rw [center, sum_mul]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hip, ht⟩ := mem_filter.mp hi
      have hgt : 1/4 ≤ (1 - g i) * t i := by linarith only [h.atom hip, he, ht]
      exact (mul_le_mul_of_nonneg_left hgt (h.mass hip)).trans_eq (by unfold varWeight; ring)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hi _ =>
      mul_nonneg (Moment.var_nonneg h.good hi) (sq_nonneg _)

end Regular
end
end LargeSieve
