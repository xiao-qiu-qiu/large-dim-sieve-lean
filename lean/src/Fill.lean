import FillD

/-! Reduction of the one-sided upper dimension condition to regular data. -/
namespace LargeSieve
open Finset Real
noncomputable section
namespace Fill

variable {κ E r B C z b ε : ℝ} {P : Factors} {g t : ℕ → ℝ}

private lemma mesh (G : Grid κ E r) (hc : Cut B E r C) (hB : 0 ≤ B)
    (hz : 1 < z) (h : UpperDim κ B z g) (n : ℕ) (hn : C ≤ r ^ n * log z) :
    ∃ Q u v, DataOK Q u v ∧ Above κ E (r ^ n) (mass Q u v) ∧
      (∀ x ≤ r ^ n, mass Q u v x = mass (primes z) g (loc z) x) ∧
      ∀ s ρ η, Estimate s ρ η Q u v →
        Estimate s ρ (η / 6 ^ n) (primes z) g (loc z) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨_, _, _, prime_data hz h, ?_, fun _ _ => rfl, fun _ _ _ he => ?_⟩
    · intro x hx
      rw [le_antisymm hx.2 hx.1]
      simp [G.pos.le]
    · simpa using he
  | succ n ih =>
    rw [pow_succ'] at hn ⊢
    have hb := pow_pos G.ratio n
    have hb1 := pow_le_one₀ G.ratio.le G.shrink.le (n := n)
    have hab := mul_le_of_le_one_left hb.le G.shrink.le
    obtain ⟨Q, u, v, hok, ha, he, ht⟩ := ih
      (hn.trans (mul_le_mul_of_nonneg_right hab (log_pos hz).le))
    have hd : mass Q u v (r ^ n) - mass Q u v (r * r ^ n) ≤
        (κ + E) * (r ^ n - r * r ^ n) := by
      rw [he _ le_rfl, he _ hab]
      exact band_moment G hc hB hz h hb hb1 hn
    obtain ⟨p, w, hp, hw, hok', ha', he'⟩ := fill_cell G hb hb1 hok ha hd
    refine ⟨_, _, _, hok', ha', fun x hx => (he' x hx).trans (he x (hx.trans hab)), ?_⟩
    intro s ρ η hest
    rw [pow_succ', ← div_div]
    exact ht _ _ _ (estimate_insert hp hw (mul_pos G.ratio hb) hest)

private lemma discrepancy (G : Grid κ E r) (he : 3 * E ≤ ε) (hb : κ * b ≤ E)
    (hb1 : b ≤ 1) (hok : DataOK P g t) (ha : Above κ E b (mass P g t))
    (hm : mass P g t b ≤ (κ + E) * b + E) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |mass P g t x - κ * x| ≤ ε := by
  intro x hx
  have hk := G.dim
  have hE := G.pos
  rw [abs_le]
  rcases le_total b x with h | h
  · obtain ⟨lo, hi⟩ := ha x ⟨h, hx.2⟩
    constructor
    · linarith only [lo, hok.nonneg b, hb, he, hE]
    · linarith only [hi, hm, he, mul_le_of_le_one_right hE.le hx.2]
  constructor
  · linarith only [hok.nonneg x, mul_le_mul_of_nonneg_left h hk.le, hb, he, hE]
  · linarith only [hok.mono h, hm, hb, he, mul_le_of_le_one_right hE.le hb1,
      mul_nonneg hk.le hx.1]

theorem transfer (G : Grid κ E r) (he : 3 * E ≤ ε) (hB : 0 ≤ B)
    {s ρ η : ℝ} (hη : 0 < η)
    (hl : ∀ (Q : Factors) (u v : ℕ → ℝ), Regular κ ε Q u v → Estimate s ρ η Q u v) :
    Lower remainder κ B s ρ := by
  obtain ⟨C, hc⟩ := cut_exists G B
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos G.pos G.dim) G.shrink
  have hb := pow_pos G.ratio n
  have hb1 := pow_le_one₀ G.ratio.le G.shrink.le (n := n)
  have hbe : κ * r ^ n ≤ E := by
    rw [mul_comm]
    exact ((lt_div_iff₀ G.dim).mp hn).le
  let K := ((primes (exp (C / r))).card : ℝ) * (C / r)
  let L := max (C / r ^ n) (K / E)
  have hC : 0 < C := (log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hc.1
  have hL : 0 < L := (div_pos hC hb).trans_le (le_max_left _ _)
  refine ⟨exp L, η / 6 ^ n, by positivity, ?_⟩
  intro z hz g h
  have hz1 := (one_lt_exp_iff.mpr hL).trans_le hz
  have hlog : L ≤ log z := (le_log_iff_exp_le (zero_lt_one.trans hz1)).mpr hz
  have hcut : C ≤ r ^ n * log z := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp ((le_max_left _ _).trans hlog)
  have hsmall : K ≤ E * log z := by
    rw [mul_comm]
    exact (div_le_iff₀ G.pos).mp ((le_max_right _ _).trans hlog)
  obtain ⟨Q, u, v, hok, ha, heq, ht⟩ := mesh G hc hB hz1 h n hcut
  have hm := first_moment G hc hB hz1 h hsmall hb hb1
  rw [← heq _ le_rfl] at hm
  have hest := ht s ρ η (estimate_unsorted hl hok (discrepancy G he hbe hb1 hok ha hm))
  intro Ω a w hits X hw hX hr
  refine hest Ω a w hits X hw hX (le_trans ?_ hr)
  exact sum_le_sum_of_subset_of_nonneg (budget_subset hz1 s)
    (fun _ _ _ => mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg _))

end Fill

/-- Independent extra labels complete the first moment at a bounded loss in
the normalized weighted remainder, uniformly in the sieve limit. -/
theorem lower_of_regular {κ B s ρ : ℝ} (hκ : 1 ≤ κ) (hB : 0 ≤ B) (hs : 1 < s)
    (hl : RegularLower κ s ρ) : Lower remainder κ B s ρ := by
  -- The transfer itself works at every level.
  let _ := hs
  obtain ⟨ε, η, hε, hη, hl⟩ := hl
  let E := min (ε / 3) 1
  have hE : 0 < E := lt_min (by positivity) zero_lt_one
  obtain ⟨r, G⟩ := Fill.grid_exists (zero_lt_one.trans_le hκ) hE (min_le_right _ _)
  exact Fill.transfer G (by linarith only [show E ≤ ε / 3 from min_le_left _ _] : 3 * E ≤ ε)
    hB hη hl

end
end LargeSieve
