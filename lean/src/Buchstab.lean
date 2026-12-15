import Square

namespace LargeSieve
open Finset

noncomputable def survivors {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (hits : Ω → Factors) (P : Factors) : ℝ := by
  classical
  exact ∑ x ∈ s, if Disjoint P (hits x) then w x else 0

def earlier (P : Factors) (p : ℕ) := P.filter (· < p)

theorem first_hit {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)
    (P : Factors) :
    survivors s w hits P + ∑ p ∈ P, survivors (s.filter (fun x => p ∈ hits x)) w hits
      (earlier P p) = ∑ x ∈ s, w x := by
  classical
  unfold survivors
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm (s := P), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Disjoint P (hits x)
  · rw [ite_eq_left h, Finset.sum_eq_zero, add_zero]
    intro p hp
    exact ite_eq_right (Finset.disjoint_left.mp h hp)
  have hn : (P ∩ hits x).Nonempty := by
    rw [Finset.not_disjoint_iff] at h
    exact ⟨h.choose, mem_inter.mpr h.choose_spec⟩
  let p := (P ∩ hits x).min' hn
  have hp := mem_inter.mp (Finset.min'_mem (P ∩ hits x) hn)
  have hd : Disjoint (earlier P p) (hits x) := by
    refine Finset.disjoint_left.mpr fun q hq hqx => ?_
    obtain ⟨hqP, lt⟩ := mem_filter.mp hq
    exact lt.not_ge (Finset.min'_le _ _ (mem_inter.mpr ⟨hqP, hqx⟩))
  rw [ite_eq_right h, zero_add, Finset.sum_eq_single_of_mem p hp.1]
  · exact (ite_eq_left hp.2).trans (ite_eq_left hd)
  intro q hq hne
  by_cases hqx : q ∈ hits x
  · have lt : p < q := lt_of_le_of_ne (Finset.min'_le _ _ (mem_inter.mpr ⟨hq, hqx⟩)) hne.symm
    have nd : ¬ Disjoint (earlier P q) (hits x) :=
      Finset.not_disjoint_iff.mpr ⟨p, mem_filter.mpr ⟨hp.1, lt⟩, hp.2⟩
    simp [nd]
  · simp [hqx]

theorem first_hit_transfer {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)
    (P : Factors) (z : ℕ) :
    survivors s w hits P = survivors s w hits (earlier P z) -
      ∑ p ∈ P with z ≤ p, survivors (s.filter (fun x => p ∈ hits x)) w hits (earlier P p) := by
  have he := first_hit s w hits (earlier P z)
  have ht := first_hit s w hits P
  have hs := Finset.sum_filter_add_sum_filter_not P (fun p => p < z)
    (fun p => survivors (s.filter (fun x => p ∈ hits x)) w hits (earlier P p))
  simp only [not_lt] at hs
  have eq : ∀ p ∈ earlier P z, earlier (earlier P z) p = earlier P p := by
    intro p hp
    have lt := (mem_filter.mp hp).2
    ext q
    simp only [earlier, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans lt⟩, h.2⟩⟩
  rw [Finset.sum_congr rfl (fun p hp => congrArg
    (survivors (s.filter (fun x => p ∈ hits x)) w hits) (eq p hp))] at he
  rw [← hs, add_comm _ (∑ _ ∈ _, _), ← add_assoc] at ht
  apply eq_sub_iff_add_eq.mpr
  exact add_right_cancel (ht.trans he.symm)

theorem fibre_budget (P : Factors) (F : ℕ → Finset Factors) (D : Finset Factors)
    (r : Factors → ℝ) (hlt : ∀ p ∈ P, ∀ d ∈ F p, ∀ q ∈ d, q < p)
    (hin : ∀ p ∈ P, ∀ d ∈ F p, insert p d ∈ D) :
    4 * ∑ p ∈ P, remainder (F p) (fun d => r (insert p d)) ≤ remainder D r := by
  let f : (Σ _ : ℕ, Factors) → Factors := fun a => insert a.1 a.2
  have inj : Set.InjOn f (P.sigma F : Set (Σ _ : ℕ, Factors)) := by
    rintro ⟨p,d⟩ ha ⟨q,e⟩ hb eq
    obtain ⟨hp, hd⟩ := mem_sigma.mp ha
    obtain ⟨hq, he⟩ := mem_sigma.mp hb
    change insert p d = insert q e at eq
    have pq : p = q := by
      have h₁ := mem_insert.mp (eq ▸ mem_insert_self p d : p ∈ insert q e)
      have h₂ := mem_insert.mp (eq.symm ▸ mem_insert_self q e : q ∈ insert p d)
      rcases h₁ with h | h
      · exact h
      rcases h₂ with k | k
      · exact k.symm
      exact False.elim ((hlt q hq e he p h).asymm (hlt p hp d hd q k))
    subst q
    have nd : p ∉ d := fun h => (hlt p hp d hd p h).false
    have ne : p ∉ e := fun h => (hlt p hq e he p h).false
    have de := congrArg (fun t : Factors => t.erase p) eq
    simp [nd, ne] at de
    subst e
    rfl
  have sub : (P.sigma F).image f ⊆ D := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    exact hin a.1 (mem_sigma.mp ha).1 a.2 (mem_sigma.mp ha).2
  unfold remainder
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun d => (4 : ℝ) ^ d.card * |r d|) (fun _ _ _ =>
      mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg _)))
  rw [sum_image inj, sum_sigma, mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have nd : p ∉ d := fun h => (hlt p hp d hd p h).false
  simp only [f, card_insert_of_notMem nd, pow_succ]
  ring

end LargeSieve
