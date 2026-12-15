import FillA

/-! First moments on a geometric mesh, directly from the one-sided product bound. -/
namespace LargeSieve.Fill
open Finset Real
noncomputable section

variable {κ E r B C z a b : ℝ} {g : ℕ → ℝ}

structure Grid (κ E r : ℝ) : Prop where
  dim : 0 < κ
  pos : 0 < E
  small : E ≤ 1
  ratio : 0 < r
  shrink : r < 1
  step : κ * (1 - r) = E / 2 * r

lemma grid_exists (hk : 0 < κ) (hE : 0 < E) (he : E ≤ 1) : ∃ r, Grid κ E r := by
  have hp : 0 < κ + E / 2 := by positivity
  refine ⟨κ / (κ + E / 2), hk, hE, he, by positivity, (div_lt_one hp).mpr (by linarith), ?_⟩
  field_simp
  ring

private lemma mem {p : ℕ} {y : ℝ} : p ∈ primes y ↔ (p : ℝ) < y ∧ p.Prime := by
  simp only [primes, mem_filter, mem_range, Nat.lt_ceil]

lemma prime_data (hz : 1 < z) (h : UpperDim κ B z g) :
    DataOK (primes z) g (loc z) := by
  refine ⟨h.1, fun p hp => ?_⟩
  obtain ⟨hlt, hprime⟩ := mem.mp hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  exact ⟨div_pos (log_pos hp1) (log_pos hz), (div_lt_one (log_pos hz)).mpr
    (log_lt_log (zero_lt_one.trans hp1) hlt)⟩

lemma budget_subset (hz : 1 < z) (s : ℝ) :
    budget (primes z) (loc z) s ⊆ moduli (primes z) (z ^ s) := by
  intro d hd
  obtain ⟨hd, hs⟩ := mem_filter.mp hd
  have hp (p : ℕ) (h : p ∈ d) : (0 : ℝ) < p := by
    exact_mod_cast (mem.mp (mem_powerset.mp hd h)).2.pos
  have hz' : 0 < z := zero_lt_one.trans hz
  refine mem_filter.mpr ⟨hd, (log_lt_log_iff (prod_pos hp) (rpow_pos_of_pos hz' s)).mp ?_⟩
  rw [log_prod (fun p h => (hp p h).ne'), log_rpow hz']
  unfold size loc at hs
  simp_rw [div_eq_mul_inv] at hs
  rw [← sum_mul, ← div_eq_mul_inv] at hs
  exact (div_lt_iff₀ (log_pos hz)).mp hs

private lemma log_bound (hk : 0 < κ) (hB : 0 ≤ B) (h : UpperDim κ B z g)
    {w y : ℝ} (hw : 2 ≤ w) (hwy : w ≤ y) (hy : y ≤ z) :
    ∑ p ∈ band y w, g p ≤ κ * (log y / log w - 1) + B / log w := by
  have good (p : ℕ) (hp : p ∈ band y w) : 0 ≤ g p ∧ g p < 1 := by
    obtain ⟨hlt, hprime⟩ := mem.mp (mem_filter.mp hp).1
    exact h.1 p (mem.mpr ⟨hlt.trans_le hy, hprime⟩)
  have hp (p : ℕ) (hm : p ∈ band y w) := sub_pos.mpr (good p hm).2
  have hw' := log_pos (show 1 < w by linarith)
  have hy' := log_pos (show 1 < y by linarith)
  have hq := div_pos hy' hw'
  have herr := div_nonneg hB hw'.le
  have hpos : 0 < 1 + B / log w := by positivity
  calc
    _ ≤ log (V (band y w) g)⁻¹ := by
      rw [log_inv, V, log_prod (fun p hm => (hp p hm).ne'), ← sum_neg_distrib]
      exact sum_le_sum fun p hm => by linarith only [log_le_sub_one_of_pos (hp p hm)]
    _ ≤ _ := log_le_log (inv_pos.mpr (prod_pos hp)) (h.2 w y hw hwy hy)
    _ ≤ _ := by
      rw [log_mul (rpow_pos_of_pos hq κ).ne' hpos.ne', log_rpow hq]
      exact add_le_add (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hq) hk.le)
        (by linarith only [log_le_sub_one_of_pos hpos])

private lemma threshold (hz : 1 < z) (hb : b ≤ 1) :
    (primes z).filter (fun p => loc z p < b) = primes (exp (b * log z)) := by
  have hle : exp (b * log z) ≤ z :=
    (le_log_iff_exp_le (zero_lt_one.trans hz)).mp (mul_le_of_le_one_left (log_pos hz).le hb)
  ext p
  simp only [mem_filter, mem]
  by_cases hp : p.Prime
  · have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [loc, div_lt_iff₀ (log_pos hz), log_lt_iff_lt_exp hp']
    exact ⟨fun h => ⟨h.2, hp⟩, fun h => ⟨⟨h.1.trans_le hle, hp⟩, h.1⟩⟩
  simp [hp]

private lemma mass_diff (hz : 1 < z) (hab : a ≤ b) (hb : b ≤ 1)
    (h : UpperDim κ B z g) :
    mass (primes z) g (loc z) b - mass (primes z) g (loc z) a ≤
      (∑ p ∈ band (exp (b * log z)) (exp (a * log z)), g p) * b := by
  let S := (primes z).filter (fun p => loc z p < b)
  have hlo : S.filter (fun p => loc z p < a) = (primes z).filter (fun p => loc z p < a) := by
    ext p
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hab⟩, h.2⟩⟩
  have hhi : S.filter (fun p => ¬ loc z p < a) =
      band (exp (b * log z)) (exp (a * log z)) := by
    rw [band, ← threshold hz hb]
    refine filter_congr fun p hp => ?_
    have hpos : (0 : ℝ) < p := by exact_mod_cast (mem.mp (mem_filter.mp hp).1).2.pos
    rw [not_lt, loc, le_div_iff₀ (log_pos hz), le_log_iff_exp_le hpos]
  have he := sum_filter_add_sum_filter_not S (fun p => loc z p < a) (fun p => g p * loc z p)
  rw [hlo] at he
  rw [← hhi, sum_mul, mass, mass, ← he, add_sub_cancel_left]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp', hlt⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact mul_le_mul_of_nonneg_left hlt.le (h.1 p hp').1

def Cut (B E r C : ℝ) : Prop := log 2 ≤ C ∧ B ≤ E / 2 * (1 - r) * C

lemma cut_exists (G : Grid κ E r) (B : ℝ) : ∃ C, Cut B E r C := by
  have hp := G.pos
  have hr := sub_pos.mpr G.shrink
  have hd : 0 < E / 2 * (1 - r) := by positivity
  refine ⟨max (log 2) (B / (E / 2 * (1 - r))), le_max_left _ _, ?_⟩
  rw [mul_comm, ← div_le_iff₀ hd]
  exact le_max_right _ _

lemma band_moment (G : Grid κ E r) (hc : Cut B E r C) (hB : 0 ≤ B)
    (hz : 1 < z) (h : UpperDim κ B z g) (hb : 0 < b) (hb1 : b ≤ 1)
    (ha : C ≤ r * b * log z) :
    mass (primes z) g (loc z) b - mass (primes z) g (loc z) (r * b) ≤
      (κ + E) * (b - r * b) := by
  have hr := G.ratio
  have he := G.pos
  have h₁ := sub_pos.mpr G.shrink
  have hl := log_pos hz
  have h₀ := zero_lt_one.trans hz
  have hab := mul_le_of_le_one_left hb.le G.shrink.le
  have hw := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp (hc.1.trans ha)
  have hwy := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hl.le)
  have hy := (le_log_iff_exp_le h₀).mp (mul_le_of_le_one_left hl.le hb1)
  have hh := log_bound G.dim hB h hw hwy hy
  rw [log_exp, log_exp] at hh
  have hratio : κ * (b * log z / (r * b * log z) - 1) = E / 2 := by
    rw [show b * log z / (r * b * log z) - 1 = (1 - r) / r by field_simp,
      ← mul_div_assoc, G.step, mul_div_cancel_right₀ _ hr.ne']
  have herr : B / (r * b * log z) ≤ E / 2 * (1 - r) :=
    (div_le_iff₀ (by positivity : 0 < r * b * log z)).mpr
      (hc.2.trans (mul_le_mul_of_nonneg_left ha (by positivity)))
  rw [hratio] at hh
  refine (mass_diff hz hab hb1 h).trans (mul_le_mul_of_nonneg_right
    (hh.trans (add_le_add le_rfl herr)) hb.le |>.trans_eq ?_)
  linarith only [congrArg (· * b) G.step]

end
end LargeSieve.Fill
