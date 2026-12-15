import ProjSquare

/-! Charge the ordinary and the marked square errors to disjoint subsets of the marks. -/
namespace LargeSieve.Projection
open Finset
noncomputable section

def slice (P : Factors) (t : ℕ → ℝ) (r : ℝ) (p : ℕ) : Finset Factors :=
  window (P.erase p) t (2 * (r + (1 - t p) / 2))

private lemma slice_budget {P : Factors} {p : ℕ} (hp : p ∈ P)
    (t : ℕ → ℝ) (r : ℝ) (R : Factors → ℝ) :
    squareBudget (slice P t r p) (fun e => R (insert p e)) ≤
      ∑ d ∈ window P t (2 * r + 1) with p ∈ d, (3 : ℝ) ^ (d.erase p).card * |R d| := by
  have hn (e : Factors) (h : e ∈ slice P t r p) : p ∉ e :=
    notMem_mono (mem_powerset.mp (mem_filter.mp h).1) (notMem_erase p P)
  unfold squareBudget
  refine sum_le_sum_of_injOn (fun e => insert p e) ?_ ?_ ?_ ?_
  · intro e he f hf eq
    have h := congrArg (fun d : Factors => d.erase p) eq
    simpa only [erase_insert (hn e he), erase_insert (hn f hf)] using h
  · intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd
    obtain ⟨heP, he'⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hp ((mem_powerset.mp heP).trans (erase_subset _ _))), ?_⟩,
      mem_insert_self _ _⟩
    rw [size, sum_insert (hn e he)]
    unfold size at he'
    linarith only [he']
  · intro e he
    rw [erase_insert (hn e he)]
  · intro d _ _
    positivity

private lemma mark_count (P d : Factors) :
    (3 : ℝ) ^ d.card + (∑ p ∈ P with p ∈ d, (3 : ℝ) ^ (d.erase p).card) ≤
      (4 : ℝ) ^ d.card := by
  have expansion : (4 : ℝ) ^ d.card = ∑ M ∈ d.powerset, (3 : ℝ) ^ (d \ M).card := by
    simpa only [prod_const_one, one_mul, prod_const, show (1 : ℝ) + 3 = 4 by norm_num] using
      prod_add (fun _ : ℕ => (1 : ℝ)) (fun _ => (3 : ℝ)) d
  rw [expansion, ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset d)), sdiff_empty]
  apply add_le_add_right
  refine sum_le_sum_of_injOn (fun p => ({p} : Factors)) ?_ ?_ ?_ ?_
  · exact fun _ _ _ _ h => singleton_injective h
  · intro M hM
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hM
    exact mem_erase.mpr ⟨singleton_ne_empty _, mem_powerset.mpr
      (singleton_subset_iff.mpr (mem_filter.mp hp).2)⟩
  · intro p _
    rw [sdiff_singleton_eq_erase]
  · intro M _ _
    positivity

theorem budget (P : Factors) (t : ℕ → ℝ) (r : ℝ) (R : Factors → ℝ) :
    squareBudget (window P t (2 * r)) R +
      (∑ p ∈ P, squareBudget (slice P t r p) (fun d => R (insert p d))) ≤
      remainder (window P t (2 * r + 1)) R := by
  have sub : window P t (2 * r) ⊆ window P t (2 * r + 1) := by
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.trans (by linarith)⟩
  have hbase : squareBudget (window P t (2 * r)) R ≤
      squareBudget (window P t (2 * r + 1)) R :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
  refine (add_le_add hbase (sum_le_sum fun _ hp => slice_budget hp t r R)).trans ?_
  simp_rw [sum_filter (s := window P t (2 * r + 1))]
  rw [sum_comm (s := P), squareBudget, ← sum_add_distrib, remainder]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_filter, ← sum_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (mark_count P d) (abs_nonneg _)

end
end LargeSieve.Projection
