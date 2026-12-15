import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace LargeSieve
open Finset

abbrev Factors := Finset ℕ

private def color (d : Factors) (ab : Factors × Factors) (p : ↥d) : Fin 3 :=
  if p.val ∈ ab.1 then (if p.val ∈ ab.2 then 2 else 0) else 1

theorem union_multiplicity (T : Finset (Factors × Factors)) (d : Factors)
    (h : ∀ ab ∈ T, ab.1 ∪ ab.2 = d) : T.card ≤ 3 ^ d.card := by
  have hinj : Set.InjOn (color d) (T : Set (Factors × Factors)) := by
    intro a ha b hb he
    have mem (p : ℕ) : (p ∈ a.1 ↔ p ∈ b.1) ∧ (p ∈ a.2 ↔ p ∈ b.2) := by
      have ea := Finset.mem_union (a := p) (s := a.1) (t := a.2)
      have eb := Finset.mem_union (a := p) (s := b.1) (t := b.2)
      rw [h a ha] at ea
      rw [h b hb] at eb
      by_cases hp : p ∈ d
      · have eq := congrFun he ⟨p, hp⟩
        simp only [color] at eq
        split_ifs at eq <;> simp_all
      · simp_all
    exact Prod.ext (Finset.ext fun p => (mem p).1) (Finset.ext fun p => (mem p).2)
  have bound := Finset.card_le_card_of_injOn (t := Finset.univ) (color d)
    (fun _ _ => Finset.mem_univ _) hinj
  simpa using bound

noncomputable def squareBudget (D : Finset Factors) (r : Factors → ℝ) : ℝ :=
  ∑ d ∈ D, (3 : ℝ) ^ d.card * |r d|

noncomputable def remainder (D : Finset Factors) (r : Factors → ℝ) : ℝ :=
  ∑ d ∈ D, (4 : ℝ) ^ d.card * |r d|

theorem square_remainder (I D : Finset Factors) (c r : Factors → ℝ) (M : ℝ)
    (hc : ∀ a ∈ I, |c a| ≤ M) (hd : ∀ a ∈ I, ∀ b ∈ I, a ∪ b ∈ D) :
    |∑ a ∈ I, ∑ b ∈ I, c a * c b * r (a ∪ b)| ≤ M ^ 2 * squareBudget D r := by
  let f := fun ab : Factors × Factors => ab.1 ∪ ab.2
  have hm : ∀ ab ∈ I ×ˢ I, f ab ∈ D := fun ab h =>
    hd _ (mem_product.mp h).1 _ (mem_product.mp h).2
  rw [← Finset.sum_product' (f := fun a b => c a * c b * r (a ∪ b)),
    ← Finset.sum_fiberwise_of_maps_to hm, squareBudget, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  let T := (I ×ˢ I).filter fun ab => f ab = d
  have hcT : (T.card : ℝ) ≤ (3 : ℝ) ^ d.card := by
    exact_mod_cast union_multiplicity T d (fun _ h => (mem_filter.mp h).2)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ab ∈ T, M ^ 2 * |r d| := by
      refine Finset.sum_le_sum fun ab hab => ?_
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp hab
      change ab.1 ∪ ab.2 = d at he
      rw [he, abs_mul, abs_mul, sq]
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hi
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hc _ ha) (hc _ hb) (abs_nonneg _)
        ((abs_nonneg _).trans (hc _ ha))) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcT (mul_nonneg (sq_nonneg M) (abs_nonneg _))).trans_eq
        (by ring)

noncomputable def intersectionMass {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (hits : Ω → Factors) (d : Factors) : ℝ :=
  ∑ x ∈ s, if d ⊆ hits x then w x else 0

noncomputable def indicatorSum (I : Finset Factors) (c : Factors → ℝ) (h : Factors) : ℝ :=
  ∑ a ∈ I, if a ⊆ h then c a else 0

theorem square_expansion {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)
    (I : Finset Factors) (c : Factors → ℝ) :
    ∑ x ∈ s, w x * indicatorSum I c (hits x) ^ 2 =
      ∑ a ∈ I, ∑ b ∈ I, c a * c b * intersectionMass s w hits (a ∪ b) := by
  unfold intersectionMass indicatorSum
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases ha : a ⊆ hits x <;> by_cases hb : b ⊆ hits x <;>
    simp [Finset.union_subset_iff, ha, hb, mul_comm]

theorem square_estimate {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)
    (I D : Finset Factors) (c g : Factors → ℝ) (X M : ℝ)
    (hc : ∀ a ∈ I, |c a| ≤ M) (hd : ∀ a ∈ I, ∀ b ∈ I, a ∪ b ∈ D) :
    |(∑ x ∈ s, w x * indicatorSum I c (hits x) ^ 2) -
      X * ∑ a ∈ I, ∑ b ∈ I, c a * c b * g (a ∪ b)| ≤
      M ^ 2 * squareBudget D (fun d => intersectionMass s w hits d - X * g d) := by
  rw [square_expansion]
  apply le_trans _ (square_remainder I D c _ M hc hd)
  apply le_of_eq
  congr 1
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end LargeSieve
