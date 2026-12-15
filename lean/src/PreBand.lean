import Statement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith

/-! A two-sided Bonferroni estimate on one band, including the first omitted
degree in the remainder sum. The elementary symmetric recursion is adapted
from `ArtinBonferroni.lean`. -/
namespace LargeSieve.Pre
open Finset
noncomputable section

def limited (P : Factors) (k : ℕ) := P.powerset.filter fun d => d.card ≤ k

lemma mem_limited {P d : Factors} {k : ℕ} :
    d ∈ limited P k ↔ d ⊆ P ∧ d.card ≤ k := by simp [limited]

def elementary (P : Factors) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, density w S

private def alternating (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (-1 : ℝ) ^ j * f j

private lemma elementary_insert {P : Factors} {r : ℕ} (hr : r ∉ P) (w : ℕ → ℝ) (j : ℕ) :
    elementary (insert r P) w (j + 1) =
      elementary P w (j + 1) + w r * elementary P w j := by
  have fresh {S : Factors} (hS : S ∈ P.powersetCard j) : r ∉ S :=
    fun h => hr ((mem_powersetCard.mp hS).1 h)
  have hd : Disjoint (P.powersetCard (j + 1)) ((P.powersetCard j).image (insert r)) := by
    refine disjoint_left.mpr fun S hS h => ?_
    obtain ⟨T, _, rfl⟩ := mem_image.mp h
    exact hr ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))
  have hi : Set.InjOn (insert r : Factors → Factors) ↑(P.powersetCard j) := by
    intro S hS T hT he
    simpa only [erase_insert (fresh hS), erase_insert (fresh hT)] using
      congrArg (fun U : Factors => U.erase r) he
  unfold elementary density
  rw [powersetCard_succ_insert hr, sum_union hd, sum_image hi, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ hS => prod_insert (fresh hS))

private lemma alternating_insert {P : Factors} {r : ℕ} (hr : r ∉ P) (w : ℕ → ℝ) (k : ℕ) :
    alternating (elementary (insert r P) w) (k + 1) =
      alternating (elementary P w) (k + 1) - w r * alternating (elementary P w) k := by
  unfold alternating
  rw [sum_range_succ', sum_range_succ' (fun j => (-1 : ℝ) ^ j * elementary P w j),
    add_sub_right_comm, mul_sum, ← sum_sub_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) ?_
  · rw [elementary_insert hr, pow_succ]
    ring
  · simp [elementary, density]

private lemma truncation (P : Factors) (w : ℕ → ℝ)
    (hw : ∀ r ∈ P, w r ∈ Set.Icc 0 1) (k : ℕ) :
    |alternating (elementary P w) k - V P w| ≤ elementary P w k := by
  unfold V
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [alternating, elementary, density]
    | succ k =>
      have he (j : ℕ) : (∅ : Factors).powersetCard (j + 1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      simp [alternating, sum_range_succ', elementary, he, density]
  | @insert r P hr ih =>
    cases k with
    | zero =>
      have hprod := prod_nonneg (s := insert r P) (f := fun p => 1 - w p)
        (fun p hp => sub_nonneg.mpr (hw p hp).2)
      simp only [alternating, range_zero, sum_empty, zero_sub, abs_neg, abs_of_nonneg hprod,
        elementary, powersetCard_zero, sum_singleton, density, prod_empty]
      exact prod_le_one₀ (fun p hp => sub_nonneg.mpr (hw p hp).2)
        (fun p hp => sub_le_self _ (hw p hp).1)
    | succ k =>
      have hp := fun p (h : p ∈ P) => hw p (mem_insert_of_mem h)
      have hw0 := (hw r (mem_insert_self _ _)).1
      rw [alternating_insert hr, prod_insert hr, elementary_insert hr,
        show ∀ a b c : ℝ, a - w r * b - (1 - w r) * c = (a - c) - w r * (b - c)
          from fun _ _ _ => by ring]
      refine (abs_sub _ _).trans (add_le_add (ih hp (k + 1)) ?_)
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left (ih hp k) hw0

variable {Ω : Type} (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)

private def degreeMass (P : Factors) (k : ℕ) : ℝ :=
  ∑ d ∈ P.powersetCard k, intersectionMass a w hits d

private lemma sample_truncation (P : Factors) (hw : ∀ x ∈ a, 0 ≤ w x) (k : ℕ) :
    |alternating (degreeMass a w hits P) k - survivors a w hits P| ≤
      degreeMass a w hits P k := by
  classical
  let v (x : Ω) (p : ℕ) : ℝ := if p ∈ hits x then 1 else 0
  have hdeg (j : ℕ) :
      degreeMass a w hits P j = ∑ x ∈ a, w x * elementary P (v x) j := by
    unfold degreeMass intersectionMass elementary density
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
    simp [v, prod_boole, subset_iff]
  have he (x : Ω) : (if Disjoint P (hits x) then w x else 0) = w x * V P (v x) := by
    unfold V
    by_cases h : Disjoint P (hits x)
    · rw [ite_eq_left h, prod_eq_one (fun p hp => by simp [v, disjoint_left.mp h hp]), mul_one]
    rw [ite_eq_right h]
    obtain ⟨p, hp, hx⟩ := not_disjoint_iff.mp h
    rw [prod_eq_zero hp (by simp [v, hx]), mul_zero]
  simp only [alternating, hdeg, survivors, he, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  simp_rw [mul_left_comm _ (w x), ← mul_sum, ← mul_sub, abs_mul, abs_of_nonneg (hw x hx)]
  exact mul_le_mul_of_nonneg_left (truncation P (v x) (fun p _ => by
    by_cases h : p ∈ hits x <;> simp [v, h]) k) (hw x hx)

private lemma group_degrees (P : Factors) (k : ℕ) (f : Factors → ℝ) :
    ∑ d ∈ limited P k, f d = ∑ j ∈ range (k + 1), ∑ d ∈ P.powersetCard j, f d := by
  have hm : ∀ d ∈ limited P k, d.card ∈ range (k + 1) := fun _ hd =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_limited.mp hd).2)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, mem_limited, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, h.2.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))⟩, h.2⟩⟩

theorem band_error (P : Factors) (g : ℕ → ℝ) (N : ℝ) (k : ℕ)
    (hw : ∀ x ∈ a, 0 ≤ w x) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hN : 0 ≤ N) :
    |survivors a w hits P - N * V P g| ≤ 2 * N * elementary P g k +
      ∑ d ∈ limited P k, |intersectionMass a w hits d - N * density g d| := by
  let err := fun j => ∑ d ∈ P.powersetCard j, |intersectionMass a w hits d - N * density g d|
  have hd (j : ℕ) : |degreeMass a w hits P j - N * elementary P g j| ≤ err j := by
    rw [degreeMass, elementary, mul_sum, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hl : |alternating (degreeMass a w hits P) k - N * alternating (elementary P g) k| ≤
      ∑ j ∈ range k, err j := by
    rw [alternating, alternating, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [mul_left_comm N, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hd j
  have ht := (sample_truncation a w hits P hw k).trans
    (sub_le_iff_le_add.mp (abs_le.mp (hd k)).2)
  rw [abs_sub_comm] at ht
  have hm : |N * alternating (elementary P g) k - N * V P g| ≤ N * elementary P g k := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hN]
    exact mul_le_mul_of_nonneg_left
      (truncation P g (fun p hp => ⟨(hg p hp).1, (hg p hp).2.le⟩) k) hN
  rw [group_degrees, sum_range_succ]
  refine ((abs_sub_le _ _ _).trans (add_le_add ht
    ((abs_sub_le _ _ _).trans (add_le_add hl hm)))).trans_eq ?_
  change err k + N * elementary P g k + ((∑ j ∈ range k, err j) + N * elementary P g k) =
    2 * N * elementary P g k + ((∑ j ∈ range k, err j) + err k)
  ring

lemma V_pos {P : Factors} {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) :
    0 < V P g :=
  prod_pos fun p hp => sub_pos.mpr (hg p hp).2

lemma den_nonneg {P : Factors} {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    {d : Factors} (hd : d ⊆ P) : 0 ≤ density g d :=
  prod_nonneg fun p hp => (hg p (hd hp)).1

/-- A common exponential moment bound for a single degree, a band, or the large primes. -/
theorem moment {P : Factors} {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (t : ℕ) {D : Finset Factors} (hD : ∀ d ∈ D, d ⊆ P) :
    ∑ d ∈ D, (t : ℝ) ^ d.card * density g d ≤ (V P g)⁻¹ ^ t := by
  have hs : D ⊆ P.powerset := fun d hd => mem_powerset.mpr (hD d hd)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ h _ =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (den_nonneg hg (mem_powerset.mp h)))).trans ?_
  have hprod : ∀ d : Factors, (t : ℝ) ^ d.card * density g d = ∏ p ∈ d, (t : ℝ) * g p := by
    intro d
    rw [prod_mul_distrib, prod_const, density]
  simp_rw [hprod]
  rw [← prod_one_add, V, ← prod_inv_distrib, ← prod_pow]
  refine prod_le_prod₀ (fun p hp => add_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg t) (hg p hp).1)) fun p hp => ?_
  obtain ⟨h0, h1⟩ := hg p hp
  refine (one_add_mul_le_pow (by linarith : -2 ≤ g p) t).trans
    (pow_le_pow_left₀ (by linarith) ?_ _)
  rw [← one_div, le_div_iff₀ (sub_pos.mpr h1)]
  nlinarith [sq_nonneg (g p)]

lemma elementary_bound {P : Factors} {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (t k : ℕ) : (t : ℝ) ^ k * elementary P g k ≤ (V P g)⁻¹ ^ t := by
  refine le_trans ?_ (moment hg t (D := P.powersetCard k) fun _ h => (mem_powersetCard.mp h).1)
  rw [elementary, mul_sum]
  exact le_of_eq (sum_congr rfl fun d hd => by rw [(mem_powersetCard.mp hd).2])

end
end LargeSieve.Pre
