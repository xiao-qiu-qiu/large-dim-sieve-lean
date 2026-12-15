import Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pulling a sieve estimate back through an injective change of labels. -/
namespace LargeSieve.Fill
open Finset
noncomputable section

def mass (P : Factors) (g t : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ P with t p < x, g p * t p

structure DataOK (P : Factors) (g t : ℕ → ℝ) : Prop where
  good : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1
  cost : ∀ p ∈ P, 0 < t p ∧ t p < 1

def Estimate (s ρ η : ℝ) (P : Factors) (g t : ℕ → ℝ) : Prop :=
  ∀ (Ω : Type) (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
    (∀ x ∈ a, 0 ≤ w x) → 0 < X →
    remainder (budget P t s) (fun d => intersectionMass a w hits d - X * density g d)
      ≤ η * (X * V P g) →
    ρ * (X * V P g) ≤ survivors a w hits P

variable {P : Factors} {g t : ℕ → ℝ} {s ρ η κ ε : ℝ}

lemma DataOK.mono (h : DataOK P g t) : Monotone (mass P g t) := by
  intro x y hxy
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans_le hxy⟩)
    (fun p hp _ => mul_nonneg (h.good p (mem_filter.mp hp).1).1
      (h.cost p (mem_filter.mp hp).1).1.le)

lemma DataOK.nonneg (h : DataOK P g t) (x : ℝ) : 0 ≤ mass P g t x :=
  sum_nonneg fun p hp => mul_nonneg (h.good p (mem_filter.mp hp).1).1
    (h.cost p (mem_filter.mp hp).1).1.le

private lemma sorted_labels (P : Factors) (t : ℕ → ℝ) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧
      ∀ p ∈ P, ∀ q ∈ P, f p < f q → t p ≤ t q := by
  let before (p q : ℕ) := t p < t q ∨ (t p = t q ∧ p < q)
  let rank (p : ℕ) := (P.filter (fun q => before q p)).card
  let f (p : ℕ) := if p ∈ P then rank p else P.card + p
  have irr (p : ℕ) : ¬before p p := by simp [before]
  have lt (p : ℕ) (hp : p ∈ P) : f p < P.card := by
    rw [show f p = rank p by simp [f, hp]]
    exact card_lt_card ⟨filter_subset _ _, fun h => irr p (mem_filter.mp (h hp)).2⟩
  have inc (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) (h : before p q) :
      f p < f q := by
    simp only [f, ite_eq_left hp, ite_eq_left hq, rank]
    refine card_lt_card ⟨?_, fun e =>
      irr p (mem_filter.mp (e (mem_filter.mpr ⟨hp, h⟩))).2⟩
    intro k hk
    obtain ⟨hkp, hkb⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkp, ?_⟩
    rcases hkb with h₁ | ⟨h₁, h₂⟩ <;> rcases h with h₃ | ⟨h₃, h₄⟩
    · exact Or.inl (h₁.trans h₃)
    · exact Or.inl (h₁.trans_eq h₃)
    · exact Or.inl (h₁.trans_lt h₃)
    · exact Or.inr ⟨h₁.trans h₃, h₂.trans h₄⟩
  refine ⟨f, ?_, fun p hp q hq h => le_of_not_gt fun e =>
    h.asymm (inc q hq p hp (Or.inl e))⟩
  intro p q eq
  by_cases hp : p ∈ P
  · by_cases hq : q ∈ P
    · rcases lt_trichotomy (t p) (t q) with h | h | h
      · exact False.elim ((inc p hp q hq (Or.inl h)).ne eq)
      · rcases lt_trichotomy p q with k | k | k
        · exact False.elim ((inc p hp q hq (Or.inr ⟨h, k⟩)).ne eq)
        · exact k
        · exact False.elim ((inc q hq p hp (Or.inr ⟨h.symm, k⟩)).ne eq.symm)
      · exact False.elim ((inc q hq p hp (Or.inl h)).ne eq.symm)
    · have h := lt p hp
      rw [eq, show f q = P.card + q by simp [f, hq]] at h
      omega
  by_cases hq : q ∈ P
  · have h := lt q hq
    rw [← eq, show f p = P.card + p by simp [f, hp]] at h
    omega
  simpa [f, hp, hq] using eq

theorem estimate_unsorted
    (hl : ∀ (Q : Factors) (u v : ℕ → ℝ), Regular κ ε Q u v → Estimate s ρ η Q u v)
    (h : DataOK P g t) (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |mass P g t x - κ * x| ≤ ε) :
    Estimate s ρ η P g t := by
  obtain ⟨f, hf, hs⟩ := sorted_labels P t
  let u := g ∘ Function.invFun f
  let v := t ∘ Function.invFun f
  have hu (p : ℕ) : u (f p) = g p := congrArg g (Function.leftInverse_invFun hf p)
  have hv (p : ℕ) : v (f p) = t p := congrArg t (Function.leftInverse_invFun hf p)
  have hr : Regular κ ε (P.image f) u v := by
    constructor
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      rw [hu]
      exact h.good i hi
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      rw [hv]
      exact h.cost i hi
    · intro p hp q hq
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
      rw [hv, hv]
      exact hs i hi j hj
    · intro x hx
      rw [sum_filter, sum_image hf.injOn]
      simpa only [mass, sum_filter, hu, hv] using hd x hx
  have hV : V (P.image f) u = V P g := by
    rw [V, prod_image hf.injOn]
    simp only [hu, V]
  intro Ω a w hits X hw hX he
  let H (x : Ω) := (hits x).image f
  have hdj (x : Ω) : Disjoint (P.image f) (H x) ↔ Disjoint P (hits x) := by
    have e := disjoint_map (s := P) (t := hits x) (⟨f, hf⟩ : ℕ ↪ ℕ)
    rw [map_eq_image, map_eq_image] at e
    exact e
  have hsurv : survivors a w H (P.image f) = survivors a w hits P := by
    simp only [survivors, hdj]
  rw [← hV, ← hsurv]
  refine hl _ _ _ hr Ω a w H X hw hX ?_
  have hsize (d : Factors) : size v (d.image f) = size t d := by
    rw [size, sum_image hf.injOn]
    simp only [hv, size]
  have hden (d : Factors) : density u (d.image f) = density g d := by
    rw [density, prod_image hf.injOn]
    simp only [hu, density]
  have hmass (d : Factors) : intersectionMass a w H (d.image f) =
      intersectionMass a w hits d := by
    simp only [intersectionMass, H, image_subset_image_iff hf]
  rw [hV, remainder, budget, powerset_image, sum_filter, sum_image (image_injective hf).injOn]
  simpa only [remainder, budget, sum_filter, hsize, card_image_of_injective _ hf, hmass, hden]
    using he

end
end LargeSieve.Fill
