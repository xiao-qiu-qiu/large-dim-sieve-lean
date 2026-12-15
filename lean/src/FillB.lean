import FillA

/-! One independent Bernoulli factor. The extra cost only shrinks the budget. -/
namespace LargeSieve.Fill
open Finset
noncomputable section

variable {P : Factors} {p : ℕ} {g t : ℕ → ℝ} {s ρ η u v : ℝ}

def put (f : ℕ → ℝ) (p : ℕ) (x : ℝ) (q : ℕ) := if q = p then x else f q

lemma add_label (h : DataOK P g t) (hp : p ∉ P)
    (hu : 0 ≤ u ∧ u ≤ 1/2) (hv : 0 < v ∧ v < 1) :
    DataOK (insert p P) (put g p u) (put t p v) ∧
    ∀ x, mass (insert p P) (put g p u) (put t p v) x =
      (if v < x then u * v else 0) + mass P g t x := by
  have ne (q : ℕ) (hq : q ∈ P) : q ≠ p := fun e => hp (e ▸ hq)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simpa [put] using (show 0 ≤ u ∧ u < 1 from ⟨hu.1, by linarith [hu.2]⟩)
    simpa [put, ne q hq] using h.good q hq
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simpa [put] using hv
    simpa [put, ne q hq] using h.cost q hq
  intro x
  rw [mass, mass, sum_filter, sum_insert hp, sum_filter]
  refine congrArg₂ (· + ·) (by simp [put]) (sum_congr rfl fun q hq => ?_)
  simp [put, ne q hq]

private lemma remainder_insert (r R : Factors → ℝ) (hp : p ∉ P) (hu : 0 ≤ u) (hv : 0 < v)
    (he : ∀ d ⊆ P, R d = r d ∧ R (insert p d) = u * r d) :
    remainder (budget (insert p P) (put t p v) s) R ≤
      (1 + 4 * u) * remainder (budget P t s) r := by
  have fresh {d : Factors} (hd : d ∈ P.powerset) : p ∉ d :=
    fun h => hp (mem_powerset.mp hd h)
  have hj : Set.InjOn (insert p : Factors → Factors) ↑P.powerset := by
    intro d hd e hq eq
    simpa only [erase_insert (fresh hd), erase_insert (fresh hq)] using
      congrArg (fun x : Factors => x.erase p) eq
  have hdj : Disjoint P.powerset (P.powerset.image (insert p)) := by
    refine disjoint_left.mpr fun d hd he' => ?_
    obtain ⟨e, _, rfl⟩ := mem_image.mp he'
    exact fresh hd (mem_insert_self _ _)
  rw [remainder, budget, sum_filter, powerset_insert, sum_union hdj, sum_image hj,
    ← sum_add_distrib, remainder, budget, sum_filter, mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨h₀, h₁⟩ := he d (mem_powerset.mp hd)
  have hsize : size (put t p v) d = size t d := by
    refine sum_congr rfl fun q hq => ite_eq_right ?_
    exact fun e => fresh hd (e ▸ hq)
  have hsize' : size (put t p v) (insert p d) = v + size t d := by
    unfold size at *
    rw [sum_insert (fresh hd), hsize]
    simp [put]
  rw [hsize, hsize', h₀, h₁, card_insert_of_notMem (fresh hd), pow_succ, abs_mul,
    abs_of_nonneg hu]
  by_cases hlt : size t d < s
  · rw [ite_eq_left hlt]
    split
    · exact le_of_eq (by ring)
    · nlinarith only [show 0 ≤ u * (4 : ℝ) ^ d.card * |r d| by positivity]
  · rw [ite_eq_right hlt, ite_eq_right (show ¬ v + size t d < s by linarith)]
    simp

private def weight {Ω : Type} (w : Ω → ℝ) (u : ℝ) (y : Ω × Bool) :=
  (if y.2 then u else 1 - u) * w y.1

private def hit {Ω : Type} (H : Ω → Factors) (p : ℕ) (y : Ω × Bool) : Factors :=
  if y.2 then insert p (H y.1) else (H y.1).erase p

private lemma bernoulli {Ω : Type} (a : Finset Ω) (w : Ω → ℝ) (H : Ω → Factors)
    (p : ℕ) (u : ℝ) (d : Factors) (hd : p ∉ d) :
    intersectionMass (a ×ˢ univ) (weight w u) (hit H p) d = intersectionMass a w H d ∧
    intersectionMass (a ×ˢ univ) (weight w u) (hit H p) (insert p d) =
      u * intersectionMass a w H d := by
  have he (x : Ω) : d ⊆ (H x).erase p ↔ d ⊆ H x := by
    refine ⟨fun h => h.trans (erase_subset _ _), fun h q hq =>
      mem_erase.mpr ⟨fun e => hd (e ▸ hq), h hq⟩⟩
  have hi (x : Ω) : d ⊆ insert p (H x) ↔ d ⊆ H x := by
    rw [subset_insert_iff, erase_eq_of_notMem hd]
  constructor
  · rw [intersectionMass, sum_product, intersectionMass]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : d ⊆ H x <;> simp [hit, weight, he, hi, h]
    ring
  rw [intersectionMass, sum_product, intersectionMass, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : d ⊆ H x <;>
    simp [hit, weight, insert_subset_iff, he, hi, h]

private lemma survive {Ω : Type} (a : Finset Ω) (w : Ω → ℝ) (H : Ω → Factors)
    (hp : p ∉ P) (u : ℝ) :
    survivors (a ×ˢ univ) (weight w u) (hit H p) (insert p P) =
      (1 - u) * survivors a w H P := by
  rw [survivors, sum_product, survivors, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have he : Disjoint P ((H x).erase p) ↔ Disjoint P (H x) := by
    rw [disjoint_left, disjoint_left]
    exact ⟨fun h q hq hx => h hq (mem_erase.mpr ⟨fun e => hp (e ▸ hq), hx⟩),
      fun h _ hq hx => h hq (mem_erase.mp hx).2⟩
  simp [weight, hit, disjoint_insert_left, he, mul_ite]

theorem estimate_insert (hp : p ∉ P) (hu : 0 ≤ u ∧ u ≤ 1/2) (hv : 0 < v)
    (hl : Estimate s ρ η (insert p P) (put g p u) (put t p v)) :
    Estimate s ρ (η / 6) P g t := by
  intro Ω a w H X hw hX hr
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have hV : V (insert p P) (put g p u) = (1 - u) * V P g := by
    rw [V, prod_insert hp, V]
    refine congrArg₂ (· * ·) (by simp [put]) (prod_congr rfl fun q hq => ?_)
    simp [put, show q ≠ p from fun e => hp (e ▸ hq)]
  have hw' : ∀ y ∈ a ×ˢ univ, 0 ≤ weight w u y := by
    intro y hy
    exact mul_nonneg (ite_nonneg hu.1 h1.le) (hw y.1 (mem_product.mp hy).1)
  apply le_of_mul_le_mul_left _ h1
  rw [← survive a w H hp, mul_left_comm, mul_left_comm (1 - u), ← hV]
  refine hl _ _ _ _ X hw' hX ?_
  let r := fun d => intersectionMass a w H d - X * density g d
  let R := fun d => intersectionMass (a ×ˢ univ) (weight w u) (hit H p) d -
    X * density (put g p u) d
  have he : ∀ d ⊆ P, R d = r d ∧ R (insert p d) = u * r d := by
    intro d hd
    have hn : p ∉ d := fun h => hp (hd h)
    obtain ⟨h₀, h₂⟩ := bernoulli a w H p u d hn
    have hdens : density (put g p u) d = density g d := by
      refine prod_congr rfl fun q hq => ite_eq_right ?_
      exact fun e => hn (e ▸ hq)
    have hdens' : density (put g p u) (insert p d) = u * density g d := by
      unfold density at *
      rw [prod_insert hn, hdens]
      simp [put]
    simp only [R, r, h₀, h₂, hdens, hdens', true_and]
    ring
  have hnn : 0 ≤ remainder (budget P t s) r := sum_nonneg fun _ _ => by positivity
  refine (remainder_insert r R hp hu.1 hv he).trans ?_
  rw [hV]
  calc
    _ ≤ (1 - u) * 6 * remainder (budget P t s) r :=
      mul_le_mul_of_nonneg_right (by linarith [hu.2]) hnn
    _ ≤ (1 - u) * 6 * (η / 6 * (X * V P g)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

end
end LargeSieve.Fill
