import Square
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace LargeSieve
open Finset
noncomputable section

def odds (g : ℕ → ℝ) (p : ℕ) := g p / (1 - g p)

def row (g : ℕ → ℝ) (d e : Factors) :=
  (∏ p ∈ e, (-1 : ℝ) / (1 - g p)) * ∏ p ∈ d \ e, odds g p

def density (g : ℕ → ℝ) (d : Factors) := ∏ p ∈ d, g p

lemma density_union (g : ℕ → ℝ) (a b : Factors) :
    density g (a ∪ b) = (∏ p ∈ a, if p ∈ b then 1 else g p) * density g b := by
  have he : (a \ b) ∪ b = a ∪ b := by ext; simp
  unfold density
  rw [← he, prod_union Finset.sdiff_disjoint]
  congr 1
  rw [show a \ b = a.filter (fun p => p ∉ b) by ext; simp, prod_filter]
  simp

theorem row_inner (g : ℕ → ℝ) (d b : Factors) (hg : ∀ p ∈ d, g p < 1) :
    ∑ a ∈ d.powerset, row g d a * density g (a ∪ b) =
      if d ⊆ b then (-1 : ℝ) ^ d.card * density g b else 0 := by
  let u := fun p => (-1 : ℝ) / (1 - g p) * (if p ∈ b then 1 else g p)
  calc
    _ = (∏ p ∈ d, (u p + odds g p)) * density g b := by
      rw [prod_add, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [row, density_union, show (∏ p ∈ a, u p) = _ from prod_mul_distrib]
      ring
    _ = _ := by
      split
      next h =>
        rw [← Finset.prod_const]
        refine congrArg (· * density g b) (prod_congr rfl fun p hp => ?_)
        have hn := sub_ne_zero.mpr (hg p hp).ne'
        simp only [u, odds, ite_eq_left (h hp)]
        field_simp
        ring
      next h =>
        obtain ⟨p, hp, hn⟩ := Finset.not_subset.mp h
        rw [Finset.prod_eq_zero hp, zero_mul]
        simp only [u, odds, ite_eq_right hn]
        ring

def gram (g : ℕ → ℝ) (d e : Factors) : ℝ :=
  ∑ a ∈ d.powerset, ∑ b ∈ e.powerset, row g d a * row g e b * density g (a ∪ b)

lemma gram_comm (g : ℕ → ℝ) (d e : Factors) : gram g d e = gram g e d := by
  unfold gram
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [union_comm, mul_comm (row g d b)]

lemma gram_reduce (g : ℕ → ℝ) (d e : Factors) (hg : ∀ p ∈ d, g p < 1) :
    gram g d e = ∑ b ∈ e.powerset, row g e b *
      (if d ⊆ b then (-1 : ℝ) ^ d.card * density g b else 0) := by
  unfold gram
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← row_inner g d b hg, mul_sum]
  exact sum_congr rfl fun a _ => by ring

lemma gram_zero (g : ℕ → ℝ) (d e : Factors) (hg : ∀ p ∈ d, g p < 1) (h : ¬d ⊆ e) :
    gram g d e = 0 := by
  rw [gram_reduce g d e hg]
  refine sum_eq_zero fun b hb => ?_
  have hn : ¬ d ⊆ b := fun hs => h (hs.trans (mem_powerset.mp hb))
  simp [hn]

theorem orthogonal (g : ℕ → ℝ) (d e : Factors) (hd : ∀ p ∈ d, g p < 1)
    (he : ∀ p ∈ e, g p < 1) :
    gram g d e = if d = e then density (odds g) d else 0 := by
  by_cases eq : d = e
  · subst e
    rw [ite_eq_left rfl, gram_reduce g d d hd, sum_eq_single_of_mem d (mem_powerset.mpr Subset.rfl)]
    · rw [ite_eq_left Subset.rfl, row, show d \ d = ∅ by ext; simp, prod_empty, mul_one,
        ← prod_const]
      unfold density
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun p _ => by unfold odds; ring
    · intro b hb ne
      have hn : ¬ d ⊆ b := fun h => ne (Subset.antisymm (mem_powerset.mp hb) h)
      simp [hn]
  rw [ite_eq_right eq]
  by_cases h : d ⊆ e
  · rw [gram_comm]
    exact gram_zero g e d he (fun hs => eq (Subset.antisymm h hs))
  exact gram_zero g d e hd h

def rowSum (I : Finset Factors) (g : ℕ → ℝ) (a : Factors → ℝ) (e : Factors) :=
  ∑ d ∈ I, if e ⊆ d then a d * row g d e else 0

lemma rowSum_apply (I : Finset Factors) (g : ℕ → ℝ) (a f : Factors → ℝ)
    (down : ∀ d ∈ I, ∀ e : Factors, e ⊆ d → e ∈ I) :
    ∑ e ∈ I, rowSum I g a e * f e =
      ∑ d ∈ I, a d * ∑ e ∈ d.powerset, row g d e * f e := by
  unfold rowSum
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have eq : I.filter (· ⊆ d) = d.powerset := by
    ext e
    simp only [mem_filter, mem_powerset]
    exact ⟨And.right, fun h => ⟨down d hd e h,h⟩⟩
  rw [← eq, sum_filter, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp [mul_assoc]

theorem rowSum_square (I : Finset Factors) (g : ℕ → ℝ) (a : Factors → ℝ)
    (down : ∀ d ∈ I, ∀ e : Factors, e ⊆ d → e ∈ I)
    (hg : ∀ d ∈ I, ∀ p ∈ d, g p < 1) :
    (∑ x ∈ I, ∑ y ∈ I, rowSum I g a x * rowSum I g a y * density g (x ∪ y)) =
      ∑ d ∈ I, a d ^ 2 * density (odds g) d := by
  calc
    _ = ∑ x ∈ I, rowSum I g a x *
        ∑ y ∈ I, rowSum I g a y * density g (x ∪ y) := by simp_rw [mul_sum, mul_assoc]
    _ = ∑ d ∈ I, a d * ∑ e ∈ I, a e * gram g d e := by
      rw [rowSum_apply I g a _ down]
      refine sum_congr rfl fun d _ => congrArg (a d * ·) ?_
      simp_rw [rowSum_apply I g a _ down, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      unfold gram
      simp_rw [mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      rw [sum_eq_single_of_mem d hd, orthogonal g d d (hg d hd) (hg d hd), ite_eq_left rfl]
      · ring
      · intro e he ne
        rw [orthogonal g d e (hg d hd) (hg e he), ite_eq_right ne.symm, mul_zero]

end
end LargeSieve
