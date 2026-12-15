import ProjFirst
import ProjBudget

/-! The finite first-hit inequality of FirstHit, §2. -/
namespace LargeSieve
open Finset
noncomputable section

variable {P : Factors} {g t : ℕ → ℝ} {r : ℝ} {Ω : Type*}

namespace Projection

private lemma base_bound (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ht : ∀ p ∈ P, 0 < t p ∧ t p ≤ 1) (hr : 1 < r) :
    ∀ d ⊆ P, |base P g t r d| ≤ V P g * (r + 1 / 2) := by
  intro d hd
  have hs : 0 ≤ size t d := sum_nonneg fun p hp => (ht p (hd hp)).1.le
  rw [base, abs_mul, abs_of_pos (V_pos hg)]
  apply mul_le_mul_of_nonneg_left _ (V_pos hg).le
  rw [abs_le, L]
  split <;> constructor <;> linarith

private lemma mark_bound (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ht : ∀ p ∈ P, 0 < t p ∧ t p ≤ 1) (hr : 1 < r) {p : ℕ} (hp : p ∈ P) :
    ∀ d ⊆ P.erase p, |mark P g t r p d| ≤ V (P.erase p) g * (r + 1 / 2) := by
  intro d _
  have hA (q : ℕ) (hq : q ∈ earlier P p) := hg q (mem_filter.mp hq).1
  have hv : V P g ≤ V (P.erase p) g := by
    rw [V_erase hp]
    exact mul_le_of_le_one_left (V_pos (fun q hq => hg q (mem_erase.mp hq).2)).le
      (sub_le_self _ (hg p hp).1)
  rw [mark, abs_mul, abs_of_pos (V_pos hg)]
  exact mul_le_mul hv ((kernel_bound hA (ht p hp) _ _).trans (by linarith [(ht p hp).2]))
    (abs_nonneg _) ((V_pos hg).le.trans hv)

private lemma mark_support (P : Factors) (g t : ℕ → ℝ) (r : ℝ) (p : ℕ) :
    ∀ d ⊆ P.erase p, ¬size t d < r + (1 - t p) / 2 → mark P g t r p d = 0 := by
  intro d hd hn
  have hs : ¬size t (d ∩ earlier P p) <
      r - size t (d ∩ later P p) + (1 - t p) / 2 := by
    rw [split_size hd] at hn
    linarith only [hn]
  rw [mark, kernel, ite_eq_right hs, zero_mul, mul_zero]

def markedSample (P : Factors) (g t : ℕ → ℝ) (r : ℝ)
    (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (p : ℕ) : ℝ :=
  ∑ x ∈ a with p ∈ hits x, w x * poly (P.erase p) g (mark P g t r p) (hits x) ^ 2

private lemma marked_upper (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ht : ∀ p ∈ P, 0 < t p ∧ t p ≤ 1) (hr : 1 < r)
    (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (X : ℝ) {p : ℕ} (hp : p ∈ P) :
    markedSample P g t r a w hits p ≤
      X * V P g * (g p * (1 - g p) *
        mean (later P p) g t (fun x => projLoss (earlier P p) g t (t p) (r - x))) +
      (r + 1 / 2) ^ 2 * squareBudget (slice P t r p)
        (fun d => intersectionMass a w hits (insert p d) - X * density g (insert p d)) := by
  let S := a.filter fun x => p ∈ hits x
  have hg' (q : ℕ) (hq : q ∈ P.erase p) := hg q (mem_erase.mp hq).2
  have ht' (q : ℕ) (hq : q ∈ P.erase p) := (ht q (mem_erase.mp hq).2).1
  have est := poly_square hg' ht' (by linarith : 0 ≤ r + 1 / 2) _
    (mark_bound hg ht hr hp) (mark_support P g t r p) S w hits (X * g p)
  have hmass (d : Factors) : intersectionMass S w hits d =
      intersectionMass a w hits (insert p d) := by
    unfold intersectionMass S
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by simp only [insert_subset_iff, ite_and]
  have herr : squareBudget (slice P t r p)
      (fun d => intersectionMass S w hits d - X * g p * density g d) =
      squareBudget (slice P t r p)
        (fun d => intersectionMass a w hits (insert p d) - X * density g (insert p d)) := by
    refine sum_congr rfl fun d hd => ?_
    have hn := notMem_mono (mem_powerset.mp (mem_filter.mp hd).1) (notMem_erase p P)
    simp only [hmass, density, prod_insert hn, mul_assoc X]
  rw [mark_diag hp] at est
  rw [← herr]
  refine (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) est)).trans_eq ?_
  congr 1
  ring

/-- Charge the first hit to its own square, then include all other hits by positivity. -/
private lemma sample_upper (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ht : ∀ p ∈ P, 0 < t p ∧ t p ≤ 1) (r : ℝ)
    (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (hw : ∀ x ∈ a, 0 ≤ w x) :
    (∑ x ∈ a, w x * poly P g (base P g t r) (hits x) ^ 2) ≤
      mean P g t (fun x => L (r - x)) ^ 2 * survivors a w hits P +
        ∑ p ∈ P, markedSample P g t r a w hits p := by
  classical
  rw [← first_hit a (fun x => w x * poly P g (base P g t r) (hits x) ^ 2) hits P]
  apply add_le_add
  · unfold survivors
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    split
    · next hd => simp only [free hd, mul_comm, le_refl]
    · rw [mul_zero]
  · refine sum_le_sum fun p hp => ?_
    unfold survivors markedSample
    refine sum_le_sum fun x hx => ?_
    obtain ⟨ha, hh⟩ := mem_filter.mp hx
    split
    · next hd => simp only [first hg ht hp hh hd, le_refl]
    · exact mul_nonneg (hw x ha) (sq_nonneg _)

end Projection

open Projection

/-- Finite first-hit projection with absolute error constant one.
    The order is the natural order of labels, with arbitrary costs in `(0,1]`. -/
theorem finite_projection (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ht : ∀ p ∈ P, 0 < t p ∧ t p ≤ 1) (hr : 1 < r)
    (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (X : ℝ) (hw : ∀ x ∈ a, 0 ≤ w x) :
    X * V P g * phi P g t r ≤
      mean P g t (fun x => L (r - x)) ^ 2 * survivors a w hits P +
        (r + 1 / 2) ^ 2 * remainder (P.powerset.filter fun d => size t d < 2 * r + 1)
          (fun d => intersectionMass a w hits d - X * density g d) := by
  let R := fun d => intersectionMass a w hits d - X * density g d
  have hs (d : Factors) (_ : d ⊆ P) (hn : ¬size t d < r) : base P g t r d = 0 := by
    rw [base, L, ite_eq_right (mt sub_pos.mp hn), mul_zero]
  have est := poly_square hg (fun p hp => (ht p hp).1) (by linarith : 0 ≤ r + 1 / 2) _
    (base_bound hg ht hr) hs a w hits X
  rw [base_diag, ← mul_assoc X, abs_sub_comm] at est
  have low := sub_le_iff_le_add'.mp (le_trans (le_abs_self _) est)
  have upper := sample_upper hg ht r a w hits hw
  have marks := sum_le_sum fun p hp => marked_upper hg ht hr a w hits X (p := p) hp
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at marks
  have err := mul_le_mul_of_nonneg_left (budget P t r R) (sq_nonneg (r + 1 / 2))
  rw [mul_add] at err
  unfold phi
  rw [mul_sub]
  change _ ≤ _ + (r + 1 / 2) ^ 2 * remainder (window P t (2 * r + 1)) R
  unfold R at err ⊢
  linarith only [low, upper, marks, err]

end
end LargeSieve
