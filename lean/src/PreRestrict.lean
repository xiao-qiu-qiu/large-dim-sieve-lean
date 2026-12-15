import PreSplit

namespace LargeSieve.Pre
open Finset Real
noncomputable section

def cut (P : Factors) (g : ℕ → ℝ) (p : ℕ) := if p ∈ P then 0 else g p

lemma cut_dim {κ B z : ℝ} {g : ℕ → ℝ} (hg : UpperDim κ B z g) (P : Factors) :
    UpperDim κ B z (cut P g) := by
  have hc (p : ℕ) (hp : p ∈ primes z) : 0 ≤ cut P g p ∧ cut P g p ≤ g p := by
    unfold cut
    split
    · exact ⟨le_rfl, (hg.1 p hp).1⟩
    exact ⟨(hg.1 p hp).1, le_rfl⟩
  refine ⟨fun p hp => ⟨(hc p hp).1, (hc p hp).2.trans_lt (hg.1 p hp).2⟩, ?_⟩
  intro x y hx hxy hyz
  have hsub : band y x ⊆ primes z := (filter_subset _ _).trans (primes_mono hyz)
  refine le_trans ?_ (hg.2 x y hx hxy hyz)
  rw [← one_div, ← one_div]
  refine one_div_le_one_div_of_le (V_pos fun p hp => hg.1 p (hsub hp)) ?_
  exact prod_le_prod₀ (fun p hp => sub_nonneg.mpr (hg.1 p (hsub hp)).2.le)
    fun p hp => sub_le_sub_left (hc p (hsub hp)).2 1

lemma cut_V {y z : ℝ} (hyz : y ≤ z) (g : ℕ → ℝ) :
    V (primes z) (cut (primes y) g) = V (band z y) g := by
  rw [V_split hyz]
  unfold V
  rw [prod_eq_one (s := primes y) (fun p hp => by simp [cut, hp]), one_mul]
  exact prod_congr rfl fun p hp => by simp [cut, disjoint_left.mp (band_disj y z) hp]

variable {Ω : Type} (a : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)

lemma cut_survivors {y z : ℝ} (hyz : y ≤ z) :
    survivors (sift a hits (primes y)) w hits (primes z) = survivors a w hits (primes z) := by
  rw [sift_survivors, union_eq_right.mpr (primes_mono hyz)]

lemma cut_remainder (y z Y : ℝ) (g : ℕ → ℝ) (X : ℝ) :
    remainder (moduli (primes z) Y)
      (residual (sift a hits (primes y)) w hits (cut (primes y) g) X) =
    remainder (moduli (band z y) Y) (residual (sift a hits (primes y)) w hits g X) := by
  have hsub : moduli (band z y) Y ⊆ moduli (primes z) Y :=
    fun _ h => mem_mod.mpr ⟨(mem_mod.mp h).1.trans (filter_subset _ _), (mem_mod.mp h).2⟩
  unfold remainder
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun d hd => ?_
    have he : density (cut (primes y) g) d = density g d :=
      prod_congr rfl fun p hp => ite_eq_right
        (disjoint_left.mp (band_disj y z) ((mem_mod.mp hd).1 hp))
    rw [residual, he, residual]
  · intro d hd hn
    have hnd : ¬ Disjoint d (primes y) := by
      intro h
      refine hn (mem_mod.mpr ⟨fun p hp => ?_, (mem_mod.mp hd).2⟩)
      have hz := (mem_mod.mp hd).1 hp
      exact mem_filter.mpr ⟨hz, le_of_not_gt fun hy =>
        disjoint_left.mp h hp (mem_prime.mpr ⟨(mem_prime.mp hz).1, hy⟩)⟩
    obtain ⟨p, hp, hy⟩ := not_disjoint_iff.mp hnd
    have hg0 : density (cut (primes y) g) d = 0 := prod_eq_zero hp (by simp [cut, hy])
    have hm : intersectionMass (sift a hits (primes y)) w hits d = 0 :=
      sum_eq_zero fun x hx => ite_eq_right fun h =>
        disjoint_left.mp (mem_filter.mp hx).2 hy (h hp)
    simp [residual, hg0, hm]

lemma count_bound {z y s L : ℝ} {N : ℕ} (hy : 2 ≤ y) (hz : log z = L * log y)
    (hz₁ : 0 < z) (hN : s * L ≤ N) {d : Factors} (hd : d ∈ moduli (band z y) (z ^ s)) :
    d.card ≤ N := by
  have hy₁ := zero_lt_two.trans_le hy
  have hprod : y ^ d.card < z ^ s := by
    refine lt_of_le_of_lt ?_ (mem_mod.mp hd).2
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hy₁.le)
      fun p hp => (mem_filter.mp ((mem_mod.mp hd).1 hp)).2
  have h := log_le_log (pow_pos hy₁ d.card) hprod.le
  rw [log_pow, log_rpow hz₁, hz, ← mul_assoc] at h
  exact_mod_cast (le_of_mul_le_mul_right h (log_pos (one_lt_two.trans_le hy))).trans hN

lemma join_modulus {z y s κ : ℝ} {m : ℕ} (hyz : y ≤ z) (hz : 0 < z)
    (hc : cost y m ≤ z ^ (1 / κ)) {d e : Factors}
    (hd : d ∈ moduli (band z y) (z ^ s)) (he : e ∈ closedModuli (primes y) (cost y m)) :
    d ∪ e ∈ moduli (primes z) (z ^ (s + 1 / κ)) := by
  obtain ⟨hdQ, hdY⟩ := mem_mod.mp hd
  obtain ⟨heP, heY⟩ := mem_closed.mp he
  refine mem_mod.mpr ⟨union_subset (hdQ.trans (filter_subset _ _)) (heP.trans (primes_mono hyz)),
    ?_⟩
  rw [prod_union ((band_disj y z).mono hdQ heP), rpow_add hz]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (heY.trans hc)
    (prod_nonneg fun p _ => Nat.cast_nonneg p)) (mul_lt_mul_of_pos_right hdY (rpow_pos_of_pos hz _))

end
end LargeSieve.Pre
