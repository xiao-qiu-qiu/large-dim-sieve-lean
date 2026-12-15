import ProjDefs
import CoeffBound
import Mathlib.Tactic.Linarith

/-! A supported orthogonal expansion and its square on a weighted sample. -/
namespace LargeSieve.Projection
open Finset
noncomputable section

variable {Q : Factors} {g t : ℕ → ℝ} {s K : ℝ}

def window (Q : Factors) (t : ℕ → ℝ) (s : ℝ) : Finset Factors :=
  Q.powerset.filter fun d => size t d < s

def signed (g : ℕ → ℝ) (H : Factors) (p : ℕ) : ℝ :=
  (g p - if p ∈ H then 1 else 0) / (1 - g p)

def poly (Q : Factors) (g : ℕ → ℝ) (a : Factors → ℝ) (H : Factors) : ℝ :=
  ∑ d ∈ Q.powerset, a d * density (signed g H) d

def diag (Q : Factors) (g : ℕ → ℝ) (a : Factors → ℝ) : ℝ :=
  ∑ d ∈ Q.powerset, a d ^ 2 * density (odds g) d

lemma V_pos (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p < 1) : 0 < V Q g :=
  prod_pos fun p hp => sub_pos.mpr (hg p hp).2

lemma mass_one (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p < 1) :
    V Q g * normalizer Q.powerset g = 1 := by
  unfold V normalizer density
  rw [← prod_one_add, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have hn := (sub_pos.mpr (hg p hp).2).ne'
  unfold odds
  field_simp
  ring

private lemma down (ht : ∀ p ∈ Q, 0 < t p) : Downward (window Q t s) := by
  intro d hd e he
  obtain ⟨hQ, hs⟩ := mem_filter.mp hd
  have hdQ := mem_powerset.mp hQ
  refine mem_filter.mpr ⟨mem_powerset.mpr (he.trans hdQ), lt_of_le_of_lt ?_ hs⟩
  exact sum_le_sum_of_subset_of_nonneg he fun p hp _ => (ht p (hdQ hp)).le

private lemma unions (ht : ∀ p ∈ Q, 0 < t p) :
    ∀ d ∈ window Q t s, ∀ e ∈ window Q t s, d ∪ e ∈ window Q t (2 * s) := by
  intro d hd e he
  obtain ⟨hdQ, hd'⟩ := mem_filter.mp hd
  obtain ⟨heQ, he'⟩ := mem_filter.mp he
  have hsub := mem_powerset.mp hdQ
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hsub (mem_powerset.mp heQ)), ?_⟩
  have hi : 0 ≤ size t (d ∩ e) :=
    sum_nonneg fun p hp => (ht p (hsub (mem_inter.mp hp).1)).le
  have hu : size t (d ∪ e) + size t (d ∩ e) = size t d + size t e := sum_union_inter
  linarith only [hd', he', hi, hu]

private lemma signed_row (g : ℕ → ℝ) (d H : Factors) :
    density (signed g H) d =
      ∑ e ∈ d.powerset, row g d e * (if e ⊆ H then 1 else 0) := by
  calc
    _ = ∏ p ∈ d, ((if p ∈ H then (-1 : ℝ) / (1 - g p) else 0) + odds g p) := by
      refine prod_congr rfl fun p _ => ?_
      unfold signed odds
      split <;> ring
    _ = _ := by
      rw [prod_add]
      refine sum_congr rfl fun e _ => ?_
      rw [prod_ite_zero, row]
      by_cases he : e ⊆ H
      · rw [ite_eq_left (show ∀ p ∈ e, p ∈ H from fun _ hp => he hp), ite_eq_left he, mul_one]
      · rw [ite_eq_right (show ¬∀ p ∈ e, p ∈ H from fun h => he fun {p} hp => h p hp),
          ite_eq_right he, zero_mul, mul_zero]

private lemma row_bound (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p < 1)
    (ht : ∀ p ∈ Q, 0 < t p) (hK : 0 ≤ K)
    (a : Factors → ℝ) (ha : ∀ d ⊆ Q, |a d| ≤ V Q g * K) :
    ∀ e ∈ window Q t s, |rowSum (window Q t s) g a e| ≤ K := by
  let I := window Q t s
  have hi : I ⊆ Q.powerset := filter_subset _ _
  have hgi (d : Factors) (hd : d ∈ I) (p : ℕ) (hp : p ∈ d) :=
    hg p (mem_powerset.mp (hi hd) hp)
  have hn : V Q g * normalizer I g ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (V_pos hg).le) (mass_one hg).le
    exact sum_le_sum_of_subset_of_nonneg hi fun d hd _ =>
      density_odds_nonneg g d fun p hp => hg p (mem_powerset.mp hd hp)
  intro e he
  have hd : Downward I := down ht
  have h0 := hd e he ∅ (empty_subset _)
  have hpos := zero_lt_one.trans_le (normalizer_ge_one I g h0 hgi)
  have hc := coeff_bound I g a (V Q g * K) hd h0 hgi
    (fun d h => ha d (mem_powerset.mp (hi h))) e he
  rw [coeff, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, mul_right_comm] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_right hn hK).trans_eq (one_mul _))

/-- The diagonal is left on the whole powerset. The support condition only
    enters the conversion to indicator coefficients and the error support. -/
theorem poly_square (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p < 1)
    (ht : ∀ p ∈ Q, 0 < t p) (hK : 0 ≤ K)
    (a : Factors → ℝ) (ha : ∀ d ⊆ Q, |a d| ≤ V Q g * K)
    (hs : ∀ d ⊆ Q, ¬ size t d < s → a d = 0)
    {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (X : ℝ) :
    |(∑ x ∈ S, w x * poly Q g a (hits x) ^ 2) - X * diag Q g a| ≤
      K ^ 2 * squareBudget (window Q t (2 * s))
        (fun d => intersectionMass S w hits d - X * density g d) := by
  let I := window Q t s
  have trunc (f : Factors → ℝ → ℝ) (h : ∀ d, f d 0 = 0) :
      ∑ d ∈ Q.powerset, f d (a d) = ∑ d ∈ I, f d (a d) := by
    unfold I window
    rw [sum_filter]
    refine sum_congr rfl fun d hd => ?_
    split
    · rfl
    · next h' => rw [hs d (mem_powerset.mp hd) h', h]
  have he (H : Factors) : poly Q g a H = indicatorSum I (rowSum I g a) H := by
    have hind : indicatorSum I (rowSum I g a) H =
        ∑ e ∈ I, rowSum I g a e * (if e ⊆ H then 1 else 0) := by
      refine sum_congr rfl fun e _ => ?_
      split <;> simp
    rw [poly, hind, rowSum_apply I g a _ (down ht),
      trunc (fun d v => v * density (signed g H) d) (fun _ => zero_mul _)]
    exact sum_congr rfl fun d _ => congrArg (a d * ·) (signed_row g d H)
  have hgi (d : Factors) (hd : d ∈ I) (p : ℕ) (hp : p ∈ d) :=
    (hg p (mem_powerset.mp (mem_filter.mp hd).1 hp)).2
  simp_rw [he]
  rw [diag, trunc (fun d v => v ^ 2 * density (odds g) d) (fun _ => by simp),
    ← rowSum_square I g a (down ht) hgi]
  exact square_estimate S w hits I _ _ _ X K (row_bound hg ht hK a ha) (unions ht)

end
end LargeSieve.Projection
