import SumLossTail
import SumLossSmall

/-! Summation of the three bounds for the first-hit projection loss. -/
namespace LargeSieve
open Finset Real
noncomputable section

variable {κ ε δ B : ℝ} {P : Factors} {g t f : ℕ → ℝ}

namespace SumLoss

private lemma linear (h : Regular κ ε P g t) (hk : 0 < κ) (he : ε ≤ 1/8) (hB : 0 < B)
    {x D : ℝ} (hx : 0 < x) (hxk : 1 ≤ κ * x) (hD : 0 < D)
    {Q : Factors} (hQ : Q ⊆ P) (hband : ∀ p ∈ Q, 0 < t p ∧ t p < x)
    (hf : ∀ p ∈ Q, f p ≤ B * (t p / D)) :
    (∑ p ∈ Q, varWeight g p * f p) ≤ B / D * (2 * (κ * x)) := by
  have hm := mass_below h hk hx hQ fun p hp => (hband p hp).2
  calc
    _ ≤ B / D * (∑ p ∈ Q, g p * t p) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have ht := (hband p hp).1
      refine (mul_le_mul_of_nonneg_left (hf p hp) (Moment.var_nonneg h.good (hQ hp))).trans ?_
      exact (mul_le_mul_of_nonneg_right (Moment.var_le h.good (hQ hp))
        (by positivity : 0 ≤ B * (t p / D))).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hm, hxk, he]) (by positivity)

private lemma large (h : Regular κ ε P g t) (hk : 0 < κ) (he : ε ≤ 1/8) (hB : 0 < B)
    {x : ℝ} (hx : 0 < x) (hxk : 1 ≤ κ * x) {Q : Factors} (hQ : Q ⊆ P)
    (hle : ∀ p ∈ Q, x ≤ t p) (hf : ∀ p ∈ Q, f p ≤ B / (κ^2 * t p)) :
    (∑ p ∈ Q, varWeight g p * f p) ≤ B / κ^2 * (6 * κ / x) := by
  have sub : Q ⊆ P.filter (fun p => x ≤ t p) :=
    fun p hp => mem_filter.mpr ⟨hQ hp, hle p hp⟩
  have nonneg (p : ℕ) (hp : p ∈ P) : 0 ≤ g p / t p :=
    div_nonneg (h.good p hp).1 (h.cost p hp).1.le
  have hm : (∑ p ∈ Q, g p / t p) ≤ 6 * κ / x :=
    (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => nonneg p (mem_filter.mp hp).1)).trans
      (tail h hk he hx hxk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ B / κ^2))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have ht := hx.trans_le (hle p hp)
  refine (mul_le_mul_of_nonneg_left (hf p hp) (Moment.var_nonneg h.good (hQ hp))).trans ?_
  exact (mul_le_mul_of_nonneg_right (Moment.var_le h.good (hQ hp))
    (by positivity : 0 ≤ B / (κ^2 * t p))).trans_eq (by ring)

end SumLoss

theorem sum_loss (h : Regular κ ε P g t) (hk : 4 ≤ κ) (he : ε ≤ 1/8)
    (hδ : 0 < δ) (hB : 1 ≤ B)
    (h1 : ∀ p ∈ P, δ ≤ t p → t p < 1/κ → f p ≤ B * (t p / √κ))
    (h2 : ∀ p ∈ P, δ ≤ t p → 1/κ ≤ t p → t p < 1/√κ → f p ≤ B * (t p / κ))
    (h3 : ∀ p ∈ P, δ ≤ t p → 1/√κ ≤ t p → f p ≤ B / (κ^2 * t p)) :
    (∑ p ∈ P with δ ≤ t p, varWeight g p * f p) ≤ 100 * B / √κ := by
  have hk0 : 0 < κ := by linarith
  have hs := sqrt_pos.mpr hk0
  have hB0 := zero_lt_one.trans_le hB
  have hsq := sq_sqrt hk0.le
  have hsk : √κ ≤ κ := sqrt_le_iff.mpr ⟨hk0.le, by nlinarith⟩
  have hx : 1 ≤ κ * (1 / κ) := by rw [mul_one_div, div_self hk0.ne']
  have hy : 1 ≤ κ * (1 / √κ) := by rw [mul_one_div, le_div_iff₀ hs, one_mul]; exact hsk
  let Q := P.filter fun p => δ ≤ t p
  let R := Q.filter fun p => ¬ t p < 1/κ
  have hQ : Q ⊆ P := filter_subset _ _
  have hR : R ⊆ Q := filter_subset _ _
  have hpos (p : ℕ) (hp : p ∈ Q) : 0 < t p := hδ.trans_le (mem_filter.mp hp).2
  have first : (∑ p ∈ Q with t p < 1/κ, varWeight g p * f p) ≤ 2 * B / √κ := by
    refine (SumLoss.linear h hk0 he hB0 (by positivity) hx hs
      ((filter_subset _ _).trans hQ)
      (fun p hp => ⟨hpos p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩) ?_).trans_eq ?_
    · intro p hp
      obtain ⟨hpQ, hlt⟩ := mem_filter.mp hp
      exact h1 p (hQ hpQ) (mem_filter.mp hpQ).2 hlt
    · field_simp
  have second : (∑ p ∈ R with t p < 1/√κ, varWeight g p * f p) ≤ 2 * B / √κ := by
    refine (SumLoss.linear h hk0 he hB0 (by positivity) hy hk0
      ((filter_subset _ _).trans (hR.trans hQ))
      (fun p hp => ⟨hpos p (hR (mem_filter.mp hp).1), (mem_filter.mp hp).2⟩) ?_).trans_eq ?_
    · intro p hp
      obtain ⟨hpR, hlt⟩ := mem_filter.mp hp
      obtain ⟨hpQ, hge⟩ := mem_filter.mp hpR
      exact h2 p (hQ hpQ) (mem_filter.mp hpQ).2 (le_of_not_gt hge) hlt
    · field_simp
  have third : (∑ p ∈ R with ¬ t p < 1/√κ, varWeight g p * f p) ≤ 6 * B / √κ := by
    refine (SumLoss.large h hk0 he hB0 (by positivity) hy
      ((filter_subset _ _).trans (hR.trans hQ))
      (fun p hp => le_of_not_gt (mem_filter.mp hp).2) ?_).trans_eq ?_
    · intro p hp
      obtain ⟨hpR, hge⟩ := mem_filter.mp hp
      exact h3 p (hQ (hR hpR)) (mem_filter.mp (hR hpR)).2 (le_of_not_gt hge)
    · field_simp
      exact hsq
  rw [← sum_filter_add_sum_filter_not Q (fun p => t p < 1/κ),
    ← sum_filter_add_sum_filter_not R (fun p => t p < 1/√κ)]
  refine (add_le_add first (add_le_add second third)).trans ?_
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hs.le

end
end LargeSieve
