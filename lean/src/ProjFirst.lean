import ProjKernel

/-! Splitting at the first hit and computing the marked diagonal. -/
namespace LargeSieve.Projection
open Finset
noncomputable section

variable {P H : Factors} {p : ℕ} {g t : ℕ → ℝ} {r : ℝ}

def base (P : Factors) (g t : ℕ → ℝ) (r : ℝ) (d : Factors) : ℝ :=
  V P g * L (r - size t d)

def mark (P : Factors) (g t : ℕ → ℝ) (r : ℝ) (p : ℕ) (d : Factors) : ℝ :=
  V P g * kernel (earlier P p) g t (t p)
    (r - size t (d ∩ later P p)) (size t (d ∩ earlier P p))

lemma parts (P : Factors) (p : ℕ) : later P p ∪ earlier P p = P.erase p := by
  ext q
  simp only [later, earlier, mem_union, mem_filter, mem_erase]
  constructor
  · rintro (⟨h, lt⟩ | ⟨h, lt⟩)
    · exact ⟨lt.ne', h⟩
    · exact ⟨lt.ne, h⟩
  · rintro ⟨hne, h⟩
    exact (lt_or_gt_of_ne hne).elim (fun lt => Or.inr ⟨h, lt⟩) (fun lt => Or.inl ⟨h, lt⟩)

lemma separated (P : Factors) (p : ℕ) : Disjoint (later P p) (earlier P p) :=
  disjoint_left.mpr fun _ hb ha => (mem_filter.mp hb).2.asymm (mem_filter.mp ha).2

lemma split_size {d : Factors} (hd : d ⊆ P.erase p) (t : ℕ → ℝ) :
    size t d = size t (d ∩ later P p) + size t (d ∩ earlier P p) := by
  have hdis := disjoint_of_subset_left (inter_subset_right (s₁ := d))
    (disjoint_of_subset_right (inter_subset_right (s₁ := d)) (separated P p))
  unfold size
  rw [← sum_union hdis, ← inter_union_distrib_left, parts, inter_eq_left.mpr hd]

private lemma recover {b a : Factors} (hb : b ⊆ later P p) (ha : a ⊆ earlier P p) :
    (b ∪ a) ∩ later P p = b ∧ (b ∪ a) ∩ earlier P p = a := by
  have hb' := disjoint_of_subset_left hb (separated P p)
  have ha' := disjoint_of_subset_left ha (separated P p).symm
  simp only [union_inter_distrib_right, inter_eq_left.mpr hb, inter_eq_left.mpr ha,
    disjoint_iff_inter_eq_empty.mp hb', disjoint_iff_inter_eq_empty.mp ha', union_empty,
    empty_union, and_self]

private lemma split_sum (P : Factors) (p : ℕ) (f : Factors → ℝ) :
    (∑ d ∈ (P.erase p).powerset, f d) =
      ∑ b ∈ (later P p).powerset, ∑ a ∈ (earlier P p).powerset, f (b ∪ a) := by
  rw [← sum_product' (f := fun b a => f (b ∪ a))]
  have join (d : Factors) (hd : d ∈ (P.erase p).powerset) :
      d ∩ later P p ∪ d ∩ earlier P p = d := by
    rw [← inter_union_distrib_left, parts, inter_eq_left.mpr (mem_powerset.mp hd)]
  refine sum_bij' (fun d _ => (d ∩ later P p, d ∩ earlier P p))
    (fun ba _ => ba.1 ∪ ba.2) ?_ ?_ join ?_ (fun d hd => congrArg f (join d hd).symm)
  · exact fun _ _ => mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · intro ba h
    obtain ⟨hb, ha⟩ := mem_product.mp h
    rw [mem_powerset, ← parts]
    exact union_subset_union (mem_powerset.mp hb) (mem_powerset.mp ha)
  · intro ba h
    obtain ⟨hb, ha⟩ := mem_product.mp h
    have eq := recover (mem_powerset.mp hb) (mem_powerset.mp ha)
    exact Prod.ext eq.1 eq.2

lemma V_erase (hp : p ∈ P) (g : ℕ → ℝ) :
    V P g = (1 - g p) * V (P.erase p) g :=
  (mul_prod_erase _ _ hp).symm

private lemma miss {d : Factors} (hd : Disjoint d H) (g : ℕ → ℝ) :
    density (signed g H) d = density (odds g) d := by
  refine prod_congr rfl fun q hq => ?_
  rw [signed, ite_eq_right (disjoint_left.mp hd hq), sub_zero, odds]

lemma free (hd : Disjoint P H) (g t : ℕ → ℝ) (r : ℝ) :
    poly P g (base P g t r) H = mean P g t (fun x => L (r - x)) := by
  refine sum_congr rfl fun d h => ?_
  rw [base, miss (disjoint_of_subset_left (mem_powerset.mp h) hd), mul_right_comm]

lemma base_diag (P : Factors) (g t : ℕ → ℝ) (r : ℝ) :
    diag P g (base P g t r) = V P g * mean P g t (fun x => L (r - x) ^ 2) := by
  rw [diag, mean, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold base
  ring

/-- On a hit at `p`, pairing the subsets with and without `p` takes a difference of `L`. -/
private lemma hit_diff (hp : p ∈ P) (hgp : g p < 1) (hh : p ∈ H) (t : ℕ → ℝ) (r : ℝ) :
    poly P g (base P g t r) H =
      ∑ d ∈ (P.erase p).powerset, V P g *
        (L (r - size t d) - L (r - t p - size t d)) * density (signed g H) d := by
  have split (f : Factors → ℝ) : (∑ d ∈ P.powerset, f d) =
      (∑ d ∈ (P.erase p).powerset, f d) + ∑ d ∈ (P.erase p).powerset, f (insert p d) := by
    simpa only [insert_erase hp] using sum_powerset_insert (notMem_erase p P) f
  have hs : signed g H p = -1 := by
    rw [signed, ite_eq_left hh, div_eq_iff (sub_pos.mpr hgp).ne']
    ring
  rw [poly, split, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hn := notMem_mono (mem_powerset.mp hd) (notMem_erase p P)
  unfold base density size
  rw [prod_insert hn, hs, sum_insert hn, ← sub_sub]
  ring

theorem first (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1) (ht : ∀ q ∈ P, 0 < t q ∧ t q ≤ 1)
    (hp : p ∈ P) (hh : p ∈ H) (hd : Disjoint (earlier P p) H) (r : ℝ) :
    poly P g (base P g t r) H = poly (P.erase p) g (mark P g t r p) H := by
  have hA (q : ℕ) (hq : q ∈ earlier P p) := hg q (mem_filter.mp hq).1
  rw [hit_diff hp (hg p hp).2 hh, poly, split_sum, split_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := mem_powerset.mp hb
  have eq := kernel_mean hA (ht p hp) t (r - size t b)
  apply mul_left_cancel₀ (V_pos hA).ne'
  trans V P g * density (signed g H) b *
    diffMean (earlier P p) g t (t p) (r - size t b)
  · rw [diffMean, mean, mul_sum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_powerset.mp ha
    have dis := disjoint_of_subset_left hb' (disjoint_of_subset_right ha' (separated P p))
    have hs : size t (b ∪ a) = size t b + size t a := sum_union dis
    have hw : density (signed g H) (b ∪ a) =
        density (signed g H) b * density (signed g H) a := prod_union dis
    rw [hw, miss (disjoint_of_subset_left ha' hd), hs,
      ← sub_sub r (size t b) (size t a), ← sub_sub (r - t p) (size t b) (size t a),
      sub_right_comm r (t p) (size t b)]
    ring
  · rw [← eq, mean, mul_sum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_powerset.mp ha
    have dis := disjoint_of_subset_left hb' (disjoint_of_subset_right ha' (separated P p))
    have hw : density (signed g H) (b ∪ a) =
        density (signed g H) b * density (signed g H) a := prod_union dis
    rw [mark, (recover hb' ha').1, (recover hb' ha').2, hw, miss (disjoint_of_subset_left ha' hd)]
    ring

theorem mark_diag (hp : p ∈ P) (g t : ℕ → ℝ) (r : ℝ) :
    diag (P.erase p) g (mark P g t r p) = V P g * (1 - g p) *
      mean (later P p) g t (fun x => projLoss (earlier P p) g t (t p) (r - x)) := by
  have hv : V P g = (1 - g p) * (V (later P p) g * V (earlier P p) g) := by
    rw [V_erase hp, ← parts]
    exact congrArg ((1 - g p) * ·) (prod_union (separated P p))
  rw [diag, split_sum, mean, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [← kernel_square, mean, mul_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hb' := mem_powerset.mp hb
  have ha' := mem_powerset.mp ha
  have dis := disjoint_of_subset_left hb' (disjoint_of_subset_right ha' (separated P p))
  have hw : density (odds g) (b ∪ a) = density (odds g) b * density (odds g) a := prod_union dis
  rw [mark, (recover hb' ha').1, (recover hb' ha').2, hw, hv]
  ring

end
end LargeSieve.Projection
