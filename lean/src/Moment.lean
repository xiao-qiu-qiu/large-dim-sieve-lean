import ProjDefs
import CoeffBound
import Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact identities for a finite sum of independent Bernoulli costs. -/
namespace LargeSieve
open Finset
noncomputable section

abbrev Good (P : Factors) (g : ℕ → ℝ) := ∀ p ∈ P, 0 ≤ g p ∧ g p < 1

def center (P : Factors) (g t : ℕ → ℝ) : ℝ := ∑ p ∈ P, g p * t p

def varWeight (g : ℕ → ℝ) (p : ℕ) : ℝ := g p * (1 - g p)

namespace Moment
variable {P Q : Factors} {g t : ℕ → ℝ} {p : ℕ}

lemma restrict (hg : Good P g) (hs : Q ⊆ P) : Good Q g := fun _ h => hg _ (hs h)

lemma weight (hg : Good P g) {d : Factors} (hd : d ∈ P.powerset) :
    0 ≤ V P g * density (odds g) d :=
  mul_nonneg (prod_nonneg fun i hi => sub_nonneg.mpr (hg i hi).2.le)
    (density_odds_nonneg _ _ (restrict hg (mem_powerset.mp hd)))

lemma var_nonneg (hg : Good P g) (hp : p ∈ P) : 0 ≤ varWeight g p :=
  mul_nonneg (hg p hp).1 (sub_nonneg.mpr (hg p hp).2.le)

lemma var_le (hg : Good P g) (hp : p ∈ P) : varWeight g p ≤ g p :=
  mul_le_of_le_one_right (hg p hp).1 (sub_le_self _ (hg p hp).1)

lemma split_sum (hp : p ∉ P) (hg : g p < 1) (f : Factors → ℝ) :
    (∑ d ∈ (insert p P).powerset, V (insert p P) g * density (odds g) d * f d) =
    (1 - g p) * ∑ d ∈ P.powerset, V P g * density (odds g) d * f d +
    g p * ∑ d ∈ P.powerset, V P g * density (odds g) d * f (insert p d) := by
  have ne := (sub_pos.mpr hg).ne'
  rw [sum_powerset_insert hp, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hpd : p ∉ d := fun h => hp (mem_powerset.mp hd h)
  unfold V density
  rw [prod_insert hp, prod_insert hpd, odds]
  field_simp

lemma insert_mean (hp : p ∉ P) (hg : g p < 1) (t : ℕ → ℝ) (f : ℝ → ℝ) :
    mean (insert p P) g t f =
      (1 - g p) * mean P g t f + g p * mean P g t (fun x => f (t p + x)) := by
  unfold mean
  rw [split_sum hp hg (fun d => f (size t d))]
  refine congrArg (_ + ·) (congrArg (g p * ·) (sum_congr rfl fun d hd => ?_))
  rw [size, sum_insert (show p ∉ d from fun h => hp (mem_powerset.mp hd h))]
  rfl

lemma erase_mean (hg : Good P g) (hp : p ∈ P) (t : ℕ → ℝ) (f : ℝ → ℝ) :
    mean P g t f = (1 - g p) * mean (P.erase p) g t f +
      g p * mean (P.erase p) g t (fun x => f (t p + x)) := by
  simpa only [insert_erase hp] using insert_mean (notMem_erase p P) (hg p hp).2 t f

lemma const (hg : Good P g) (t : ℕ → ℝ) (c : ℝ) : mean P g t (fun _ => c) = c := by
  induction P using Finset.induction_on with
  | empty => simp [mean, V, density]
  | @insert p P hp ih =>
    rw [insert_mean hp (hg p (mem_insert_self _ _)).2,
      ih (restrict hg (subset_insert _ _))]
    ring

lemma union (hg : Good P g) (h : Disjoint P Q) (t : ℕ → ℝ) (f : ℝ → ℝ) :
    mean (P ∪ Q) g t f = mean P g t (fun x => mean Q g t (fun y => f (x+y))) := by
  induction P using Finset.induction_on generalizing f with
  | empty => simp [mean, V, density, size]
  | @insert p P hp ih =>
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp h
    have hgp := (hg p (mem_insert_self _ _)).2
    have H := ih (restrict hg (subset_insert _ _)) hd
    rw [insert_union, insert_mean (notMem_union.mpr ⟨hp,hn⟩) hgp, insert_mean hp hgp, H, H]
    simp only [add_assoc]

lemma mono (hg : Good P g) {f k : ℝ → ℝ} (h : ∀ x, f x ≤ k x) :
    mean P g t f ≤ mean P g t k :=
  sum_le_sum fun _ hd => mul_le_mul_of_nonneg_left (h _) (weight hg hd)

lemma bound (hg : Good P g) {f : ℝ → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    mean P g t f ≤ c := (mono hg (k := fun _ => c) h).trans_eq (const hg _ _)

lemma nonneg (hg : Good P g) {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean P g t f :=
  sum_nonneg fun _ hd => mul_nonneg (weight hg hd) (h _)

lemma add (P : Factors) (g t : ℕ → ℝ) (f k : ℝ → ℝ) :
    mean P g t (fun x => f x + k x) = mean P g t f + mean P g t k := by
  simp only [mean, mul_add, sum_add_distrib]

lemma sub (P : Factors) (g t : ℕ → ℝ) (f k : ℝ → ℝ) :
    mean P g t (fun x => f x - k x) = mean P g t f - mean P g t k := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma scale (P : Factors) (g t : ℕ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    mean P g t (fun x => c * f x) = c * mean P g t f := by
  rw [mean, mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma cdf_bounds (hg : Good P g) (t : ℕ → ℝ) (x : ℝ) :
    0 ≤ cdf P g t x ∧ cdf P g t x ≤ 1 := by
  unfold cdf
  constructor
  · exact nonneg hg fun _ => by split <;> norm_num
  · exact bound hg fun _ => by split <;> norm_num

lemma cdf_mono (hg : Good P g) (t : ℕ → ℝ) : Monotone (cdf P g t) := by
  intro x y h
  exact mono hg fun z => by split_ifs <;> linarith

end Moment
end
end LargeSieve
