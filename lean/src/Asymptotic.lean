import Statement
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-! Filter and quantitative forms of the lower sieve bound with unweighted remainder. -/

namespace LargeSieve
open Filter Finset

/-- The normalized count is a real quotient. Its liminf may be infinite. -/
def SieveLimit (κ B s ρ : ℝ) : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (z : ι → ℝ), Tendsto z l atTop →
  ∀ (g : ι → ℕ → ℝ) (Ω : ι → Type) (a : ∀ i, Finset (Ω i)) (w : ∀ i, Ω i → ℝ)
    (hits : ∀ i, Ω i → Factors) (X : ι → ℝ),
    (∀ᶠ i in l, UpperDim κ B (z i) (g i)) →
    (∀ᶠ i in l, ∀ x ∈ a i, 0 ≤ w i x) →
    (∀ᶠ i in l, 0 < X i) →
    (fun i => R₁ (moduli (primes (z i)) (z i ^ s))
      (fun d => intersectionMass (a i) (w i) (hits i) d - X i * density (g i) d))
      =o[l] (fun i => X i * V (primes (z i)) (g i)) →
    (ρ : EReal) ≤ l.liminf (fun i =>
      ((survivors (a i) (w i) (hits i) (primes (z i)) /
        (X i * V (primes (z i)) (g i)) : ℝ) : EReal))

private lemma mainTerm_pos {κ B z X : ℝ} {g : ℕ → ℝ} (hg : UpperDim κ B z g) (hX : 0 < X) :
    0 < X * V (primes z) g :=
  mul_pos hX (prod_pos fun p hp => sub_pos.mpr (hg.1 p hp).2)

theorem limit_of_lower {κ B s ρ : ℝ} (h : Lower R₁ κ B s ρ) : SieveLimit κ B s ρ := by
  obtain ⟨Z, η, hη, lower⟩ := h
  intro ι l _ z hz g Ω a w hits X hg hw hX hR
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hz.eventually (eventually_ge_atTop Z), hg, hw, hX, hR.def hη]
    with i hzi hgi hwi hXi hRi
  have hpos := mainTerm_pos hgi hXi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at hRi
  exact EReal.coe_le_coe ((le_div_iff₀ hpos).mpr
    (lower _ hzi _ hgi (Ω i) (a i) (w i) (hits i) _ hwi hXi ((le_abs_self _).trans hRi)))

/-- A fixed positive main term with unit coefficient on the unweighted error. -/
def Quantitative (κ B s : ℝ) : Prop :=
  ∃ c Z : ℝ, 0 < c ∧ ∀ z : ℝ, Z ≤ z → ∀ g : ℕ → ℝ, UpperDim κ B z g →
  ∀ (Ω : Type) (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
    (∀ x ∈ a, 0 ≤ w x) → 0 < X →
    c * (X * V (primes z) g) -
      R₁ (moduli (primes z) (z ^ s)) (fun d => intersectionMass a w hits d - X * density g d)
      ≤ survivors a w hits (primes z)

theorem quantitative_of_lower {κ B s ρ : ℝ} (hρ : 0 < ρ) (h : Lower R₁ κ B s ρ) :
    Quantitative κ B s := by
  obtain ⟨Z, η, hη, lower⟩ := h
  refine ⟨min ρ η, Z, lt_min hρ hη, ?_⟩
  intro z hz g hg Ω a w hits X hw hX
  let R := R₁ (moduli (primes z) (z ^ s)) (fun d => intersectionMass a w hits d - X * density g d)
  have hpos := (mainTerm_pos hg hX).le
  rcases le_total R (η * (X * V (primes z) g)) with hsmall | hlarge
  · have hR : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
    exact (sub_le_self _ hR).trans ((mul_le_mul_of_nonneg_right (min_le_left ρ η) hpos).trans
      (lower z hz g hg Ω a w hits X hw hX hsmall))
  · have hs : 0 ≤ survivors a w hits (primes z) := by
      unfold survivors
      exact sum_nonneg fun x hx => ite_nonneg (hw x hx) le_rfl
    exact (sub_nonpos.mpr ((mul_le_mul_of_nonneg_right (min_le_right ρ η) hpos).trans hlarge)).trans hs

end LargeSieve
