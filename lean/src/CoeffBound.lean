import Orthogonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace LargeSieve
open Finset

def Downward (I : Finset Factors) : Prop := ∀ d ∈ I, ∀ e : Factors, e ⊆ d → e ∈ I

noncomputable def normalizer (I : Finset Factors) (g : ℕ → ℝ) :=
  ∑ d ∈ I, density (odds g) d

noncomputable def coeff (I : Finset Factors) (g : ℕ → ℝ) (a : Factors → ℝ) (e : Factors) :=
  (∑ d ∈ I, if e ⊆ d then a d * row g d e else 0) / normalizer I g

lemma density_odds_nonneg (g : ℕ → ℝ) (d : Factors) (hg : ∀ p ∈ d, 0 ≤ g p ∧ g p < 1) :
    0 ≤ density (odds g) d :=
  prod_nonneg fun p hp => div_nonneg (hg p hp).1 (sub_nonneg.mpr (hg p hp).2.le)

theorem normalizer_ge_one (I : Finset Factors) (g : ℕ → ℝ) (h0 : ∅ ∈ I)
    (hg : ∀ d ∈ I, ∀ p ∈ d, 0 ≤ g p ∧ g p < 1) : 1 ≤ normalizer I g := by
  have hs := single_le_sum (f := density (odds g))
    (fun d hd => density_odds_nonneg g d (hg d hd)) h0
  simpa only [normalizer, density, prod_empty] using hs

/-- Expanding each `1 / (1 - g p)` as `1 + odds g p` gives the fiber of `r ↦ r ∪ e`. -/
theorem abs_row_fiber (I : Finset Factors) (g : ℕ → ℝ) (hd : Downward I)
    (d e : Factors) (hi : d ∈ I) (he : e ⊆ d) (hg : ∀ p ∈ d, 0 ≤ g p ∧ g p < 1) :
    |row g d e| = ∑ r ∈ I with r ∪ e = d, density (odds g) r := by
  have hfirst : |∏ p ∈ e, (-1 : ℝ) / (1 - g p)| = ∏ p ∈ e, (1 + odds g p) := by
    rw [abs_prod]
    refine prod_congr rfl fun p hp => ?_
    have hpos := sub_pos.mpr (hg p (he hp)).2
    rw [abs_div, abs_neg, abs_one, abs_of_pos hpos, odds]
    field_simp
    ring
  have hrest : 0 ≤ ∏ p ∈ d \ e, odds g p :=
    density_odds_nonneg g (d \ e) fun p hp => hg p (mem_sdiff.mp hp).1
  rw [row, abs_mul, hfirst, abs_of_nonneg hrest, prod_one_add, sum_mul]
  refine sum_bij (fun t _ => t ∪ (d \ e)) ?_ ?_ ?_ ?_
  · intro t ht
    have hte := mem_powerset.mp ht
    refine mem_filter.mpr ⟨hd d hi _ (union_subset (hte.trans he) sdiff_subset), ?_⟩
    rw [union_right_comm, union_eq_right.mpr hte, union_sdiff_of_subset he]
  · intro t ht u hu h
    have recover (v : Factors) (hv : v ∈ e.powerset) : (v ∪ (d \ e)) ∩ e = v := by
      ext p
      simp only [mem_inter, mem_union, mem_sdiff]
      exact ⟨fun h => h.1.elim id (fun h' => (h'.2 h.2).elim),
        fun h => ⟨Or.inl h, mem_powerset.mp hv h⟩⟩
    rw [← recover t ht, h, recover u hu]
  · intro r hr
    refine ⟨r ∩ e, mem_powerset.mpr inter_subset_right, ?_⟩
    rw [← (mem_filter.mp hr).2]
    ext p
    simp only [mem_union, mem_inter, mem_sdiff]
    by_cases h : p ∈ e <;> simp [h]
  · intro t ht
    have hdis : Disjoint t (d \ e) := disjoint_left.mpr fun _ hp h =>
      (mem_sdiff.mp h).2 (mem_powerset.mp ht hp)
    rw [density, prod_union hdis]

theorem coeff_bound (I : Finset Factors) (g : ℕ → ℝ) (a : Factors → ℝ) (M : ℝ)
    (hd : Downward I) (h0 : ∅ ∈ I) (hg : ∀ d ∈ I, ∀ p ∈ d, 0 ≤ g p ∧ g p < 1)
    (ha : ∀ d ∈ I, |a d| ≤ M) : ∀ e ∈ I, |coeff I g a e| ≤ M := by
  intro e he
  have hm := (abs_nonneg (a e)).trans (ha e he)
  have hn := zero_lt_one.trans_le (normalizer_ge_one I g h0 hg)
  let T := I.filter (fun d => e ⊆ d)
  have hsum : (∑ d ∈ T, |row g d e|) ≤ normalizer I g := by
    calc
      _ = ∑ d ∈ T, ∑ r ∈ I with r ∪ e = d, density (odds g) r := by
        refine sum_congr rfl fun d h => ?_
        obtain ⟨hi, hs⟩ := mem_filter.mp h
        exact abs_row_fiber I g hd d e hi hs (hg d hi)
      _ = ∑ r ∈ I with r ∪ e ∈ T, density (odds g) r :=
        sum_fiberwise_eq_sum_filter I T (fun r => r ∪ e) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r hr _ =>
        density_odds_nonneg g r (hg r hr)
  rw [coeff, abs_div, abs_of_pos hn, div_le_iff₀ hn, ← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hsum hm))
  rw [mul_sum]
  refine sum_le_sum fun d h => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ha d (mem_filter.mp h).1) (abs_nonneg _)

end LargeSieve
