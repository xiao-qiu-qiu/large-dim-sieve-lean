import PreBand

namespace LargeSieve.Pre
open Finset
noncomputable section

def closedModuli (P : Factors) (Y : ℝ) :=
  P.powerset.filter fun d : Factors => (∏ p ∈ d, (p : ℝ)) ≤ Y

lemma mem_closed {P d : Factors} {Y : ℝ} :
    d ∈ closedModuli P Y ↔ d ⊆ P ∧ (∏ p ∈ d, (p : ℝ)) ≤ Y := by
  simp [closedModuli]

lemma mem_mod {P d : Factors} {Y : ℝ} :
    d ∈ moduli P Y ↔ d ⊆ P ∧ (∏ p ∈ d, (p : ℝ)) < Y := by
  simp [moduli]

/-- Disjoint supports allow us to pay for each composite modulus just once. -/
theorem sum_unions {P Q : Factors} {D E F : Finset Factors} (hPQ : Disjoint P Q)
    (hD : ∀ d ∈ D, d ⊆ P) (hE : ∀ e ∈ E, e ⊆ Q)
    (hF : ∀ d ∈ D, ∀ e ∈ E, d ∪ e ∈ F) (r : Factors → ℝ) :
    ∑ d ∈ D, ∑ e ∈ E, |r (d ∪ e)| ≤ R₁ F r := by
  let join := fun u : Factors × Factors => u.1 ∪ u.2
  have recover (u : Factors × Factors) (hu : u ∈ D ×ˢ E) :
      (join u ∩ P, join u ∩ Q) = u := by
    obtain ⟨hd, he⟩ := mem_product.mp hu
    have hdP := hD _ hd
    have heQ := hE _ he
    have heP := disjoint_iff_inter_eq_empty.mp (hPQ.symm.mono_left heQ)
    have hdQ := disjoint_iff_inter_eq_empty.mp (hPQ.mono_left hdP)
    simp only [join, union_inter_distrib_right, heP, hdQ, inter_eq_left.mpr hdP,
      inter_eq_left.mpr heQ, union_empty, empty_union]
  have inj : Set.InjOn join ↑(D ×ˢ E) := by
    intro u hu v hv eq
    exact (recover u hu).symm.trans (eq ▸ recover v hv)
  have sub : (D ×ˢ E).image join ⊆ F := by
    intro f hf
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hf
    exact hF _ (mem_product.mp hu).1 _ (mem_product.mp hu).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun f => |r f|) (fun _ _ _ => abs_nonneg _))
  rw [sum_image inj, sum_product]

variable {Ω : Type} (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)

def sift (P : Factors) := a.filter fun x => Disjoint P (hits x)

def fibre (d : Factors) := a.filter fun x => d ⊆ hits x

def residual (g : ℕ → ℝ) (X : ℝ) (d : Factors) :=
  intersectionMass a w hits d - X * density g d

lemma sift_mass (P d : Factors) :
    intersectionMass (sift a hits P) w hits d = survivors (fibre a hits d) w hits P := by
  unfold intersectionMass sift survivors fibre
  rw [sum_filter, sum_filter]
  exact sum_congr rfl fun x _ => by split_ifs <;> rfl

lemma sift_survivors (P Q : Factors) :
    survivors (sift a hits P) w hits Q = survivors a w hits (P ∪ Q) := by
  unfold survivors sift
  rw [sum_filter]
  exact sum_congr rfl fun x _ => by simp [ite_and]

lemma fibre_residual (g : ℕ → ℝ) (X : ℝ) {d e : Factors} (h : Disjoint d e) :
    residual (fibre a hits d) w hits g (X * density g d) e =
      residual a w hits g X (d ∪ e) := by
  unfold residual fibre intersectionMass density
  rw [sum_filter, prod_union h, mul_assoc]
  exact congrArg (· - _) (sum_congr rfl fun x _ => by simp [union_subset_iff, ite_and])

/-- In each band the relative error from the smaller primes is amplified by
at most `K²`. Take a moment `t ≥ 2K²` so that one extra degree absorbs it. -/
def loss (K : ℝ) (t m : ℕ) := 4 * K ^ t * K / (t : ℝ) ^ m

lemma loss_nonneg {K : ℝ} (hK : 0 ≤ K) (t m : ℕ) : 0 ≤ loss K t m :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK _)) hK)
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem loss_step {P : Factors} {g : ℕ → ℝ} {K : ℝ} {t : ℕ} (m : ℕ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hV : (V P g)⁻¹ ≤ K)
    (ht : 0 < (t : ℝ)) (hT : 2 * K * K ≤ (t : ℝ)) :
    2 * elementary P g m + loss K t (m + 1) * (∑ d ∈ limited P m, density g d) ≤
      loss K t m * V P g := by
  have hv := V_pos hg
  have hk := (inv_pos.mpr hv).trans_le hV
  have hvk : 1 ≤ K * V P g := by rwa [← one_div, div_le_iff₀ hv] at hV
  have hp := pow_pos ht m
  have htop := (elementary_bound hg t m).trans (pow_le_pow_left₀ (inv_pos.mpr hv).le hV t)
  have hsum : ∑ d ∈ limited P m, density g d ≤ K := by
    refine le_trans ?_ hV
    simpa using moment hg 1 (D := limited P m) (fun _ hd => (mem_limited.mp hd).1)
  have htail : loss K t (m + 1) * K ≤ 2 * K ^ t / (t : ℝ) ^ m := by
    rw [loss, pow_succ, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hp ht) hp]
    calc
      _ = 2 * K ^ t * (t : ℝ) ^ m * (2 * K * K) := by ring
      _ ≤ 2 * K ^ t * (t : ℝ) ^ m * t :=
        mul_le_mul_of_nonneg_left hT (mul_nonneg (mul_nonneg zero_le_two (pow_pos hk t).le) hp.le)
      _ = _ := by ring
  have hhead : 2 * elementary P g m ≤ 2 * K ^ t / (t : ℝ) ^ m := by
    rw [le_div_iff₀ hp, mul_assoc, mul_comm (elementary P g m)]
    exact mul_le_mul_of_nonneg_left htop zero_le_two
  refine (add_le_add hhead
    ((mul_le_mul_of_nonneg_left hsum (loss_nonneg hk.le t (m + 1))).trans htail)).trans ?_
  calc
    _ = 4 * K ^ t / (t : ℝ) ^ m * 1 := by ring
    _ ≤ 4 * K ^ t / (t : ℝ) ^ m * (K * V P g) :=
      mul_le_mul_of_nonneg_left hvk
        (div_nonneg (mul_nonneg (by norm_num) (pow_pos hk t).le) hp.le)
    _ = _ := by unfold loss; ring

end
end LargeSieve.Pre
