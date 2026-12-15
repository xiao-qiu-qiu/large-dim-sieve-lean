import PreSum

namespace LargeSieve.Pre
open Finset Real
noncomputable section

lemma mem_prime {p : ℕ} {y : ℝ} : p ∈ primes y ↔ p.Prime ∧ (p : ℝ) < y := by
  rw [primes, mem_filter, mem_range, Nat.lt_ceil, and_comm]

lemma prime_two {p : ℕ} {y : ℝ} (hp : p ∈ primes y) : 2 ≤ (p : ℝ) := by
  exact_mod_cast (mem_prime.mp hp).1.two_le

lemma primes_mono {x y : ℝ} (h : x ≤ y) : primes x ⊆ primes y := by
  intro p hp
  obtain ⟨hpr, hx⟩ := mem_prime.mp hp
  exact mem_prime.mpr ⟨hpr, hx.trans_le h⟩

lemma primes_split {x y : ℝ} (h : x ≤ y) : primes y = primes x ∪ band y x := by
  ext p
  simp only [mem_union, band, mem_filter]
  exact ⟨fun hp => (lt_or_ge (p : ℝ) x).imp
    (fun hx => mem_prime.mpr ⟨(mem_prime.mp hp).1, hx⟩) (fun hx => ⟨hp, hx⟩),
    fun hp => hp.elim (fun hx => primes_mono h hx) And.left⟩

lemma band_disj (x y : ℝ) : Disjoint (band y x) (primes x) := by
  exact disjoint_left.mpr fun _ h₁ h₂ => (mem_prime.mp h₂).2.not_ge (mem_filter.mp h₁).2

lemma V_split {x y : ℝ} (h : x ≤ y) (g : ℕ → ℝ) :
    V (primes y) g = V (primes x) g * V (band y x) g := by
  unfold V
  rw [primes_split h, prod_union (band_disj x y).symm]

def dimFactor (B : ℝ) := 1 + B / log 2

def cap (κ B : ℝ) := (2 : ℝ) ^ κ * dimFactor B

lemma factor_pos {B : ℝ} (hB : 0 ≤ B) : 0 < dimFactor B :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hB (log_pos one_lt_two).le)

lemma cap_pos {κ B : ℝ} (hB : 0 ≤ B) : 0 < cap κ B :=
  mul_pos (rpow_pos_of_pos zero_lt_two _) (factor_pos hB)

lemma band_dim {κ B z y x R : ℝ} {g : ℕ → ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hg : UpperDim κ B z g) (hx : 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hR : log y ≤ R * log x) :
    (V (band y x) g)⁻¹ ≤ R ^ κ * dimFactor B := by
  have h₁ := log_pos (one_lt_two.trans_le hx)
  have h₂ := log_pos (one_lt_two.trans_le (hx.trans hxy))
  have h₃ := div_pos h₂ h₁
  have hr := (div_le_iff₀ h₁).mpr hR
  refine (hg.2 x y hx hxy hyz).trans (mul_le_mul (rpow_le_rpow h₃.le hr hκ)
    (add_le_add le_rfl (div_le_div_of_nonneg_left hB (log_pos one_lt_two)
      (log_le_log zero_lt_two hx))) ?_ (rpow_pos_of_pos (h₃.trans_le hr) κ).le)
  exact add_nonneg zero_le_one (div_nonneg hB h₁.le)

lemma sqrt_le_self {y : ℝ} (hy : 1 ≤ y) : √y ≤ y := by
  exact (Real.sqrt_le_iff).mpr ⟨zero_le_one.trans hy, by nlinarith⟩

lemma sqrt_band {κ B z y : ℝ} {g : ℕ → ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hg : UpperDim κ B z g) (hy : 2 ≤ y) (hyz : y ≤ z) :
    (V (band y (√y)) g)⁻¹ ≤ cap κ B := by
  have he : band y (√y) = band y (max 2 (√y)) := by
    ext p
    simp only [band, mem_filter, max_le_iff]
    exact ⟨fun h => ⟨h.1, prime_two h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [he]
  refine band_dim hκ hB hg (le_max_left _ _)
    (max_le hy (sqrt_le_self (one_le_two.trans hy))) hyz ?_
  have h := log_le_log (sqrt_pos_of_pos (zero_lt_two.trans_le hy)) (le_max_right 2 (√y))
  rw [log_sqrt (zero_le_two.trans hy)] at h
  linarith

/-- The degree increases by one whenever the logarithmic scale halves. -/
def cost (y : ℝ) (m : ℕ) := y ^ (2 * m + 2)

theorem band_cost {y : ℝ} {m : ℕ} (hy : 1 ≤ y) {d e : Factors}
    (hd : d ∈ limited (band y (√y)) m)
    (he : e ∈ closedModuli (primes (√y)) (cost (√y) (m + 1))) :
    d ∪ e ∈ closedModuli (primes y) (cost y m) := by
  obtain ⟨hdP, hdm⟩ := mem_limited.mp hd
  obtain ⟨heP, hec⟩ := mem_closed.mp he
  have hd' : d ⊆ primes y := hdP.trans (filter_subset _ _)
  refine mem_closed.mpr ⟨union_subset hd' (heP.trans (primes_mono (sqrt_le_self hy))), ?_⟩
  have hdc : (∏ p ∈ d, (p : ℝ)) ≤ y ^ m := by
    refine le_trans ?_ (pow_le_pow_right₀ hy hdm)
    rw [← prod_const]
    exact prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) fun p hp =>
      (mem_prime.mp (hd' hp)).2.le
  rw [prod_union ((band_disj _ _).mono hdP heP)]
  refine (mul_le_mul hdc hec (prod_nonneg fun p _ => Nat.cast_nonneg p)
    (pow_nonneg (zero_le_one.trans hy) m)).trans_eq ?_
  unfold cost
  rw [show 2 * (m + 1) + 2 = 2 * (m + 2) by ring, pow_mul, sq_sqrt (zero_le_one.trans hy),
    ← pow_add, show m + (m + 2) = 2 * m + 2 by ring]

end
end LargeSieve.Pre
