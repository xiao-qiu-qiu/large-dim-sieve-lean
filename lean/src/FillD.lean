import FillB
import FillC

/-! Stop the geometric decomposition at a fixed prime bound. Above the last
mesh point maintain a discrepancy estimate relative to that point. -/
namespace LargeSieve.Fill
open Finset Real
noncomputable section

variable {κ E r B C z b : ℝ} {P : Factors} {g t : ℕ → ℝ}

private lemma tiny (hz : 1 < z) (h : UpperDim κ B z g) (hb : 0 < b)
    {D : ℝ} (hD : b * log z ≤ D)
    (hsmall : (primes (exp D)).card * D ≤ E * log z) :
    mass (primes z) g (loc z) b ≤ E := by
  let S := (primes z).filter (fun p => loc z p < b)
  have hl := log_pos hz
  have hi : S ⊆ primes (exp D) := by
    intro p hp
    obtain ⟨hm, hlt⟩ := mem_filter.mp hp
    have hprime := (mem_filter.mp hm).2
    have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ((log_lt_iff_lt_exp hp').mp
      (((div_lt_iff₀ hl).mp hlt).trans_le hD))), hprime⟩
  calc
    _ ≤ ∑ _p ∈ S, b := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hm, hlt⟩ := mem_filter.mp hp
      exact (mul_le_of_le_one_left (prime_data hz h |>.cost p hm).1.le
        (h.1 p hm).2.le).trans hlt.le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply le_of_mul_le_mul_right _ hl
      rw [mul_assoc]
      exact (mul_le_mul (Nat.cast_le.mpr (card_le_card hi)) hD
        (mul_nonneg hb.le hl.le) (Nat.cast_nonneg _)).trans hsmall

theorem first_moment (G : Grid κ E r) (hc : Cut B E r C) (hB : 0 ≤ B)
    (hz : 1 < z) (h : UpperDim κ B z g)
    (hsmall : (primes (exp (C / r))).card * (C / r) ≤ E * log z)
    (hb : 0 < b) (hb1 : b ≤ 1) :
    mass (primes z) g (loc z) b ≤ (κ + E) * b + E := by
  have hC : 0 < C := (log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hc.1
  have hlog := log_pos hz
  have hr := G.ratio
  have hk := G.dim
  have he := G.pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hC (mul_pos hb hlog)) G.shrink
  have hstop := (lt_div_iff₀ (mul_pos hb hlog)).mp hn
  clear hn
  induction n generalizing b with
  | zero =>
    rw [pow_zero, one_mul] at hstop
    have hD := (le_div_iff₀ hr).mpr
      ((mul_le_of_le_one_right (mul_pos hb hlog).le G.shrink.le).trans hstop.le)
    exact (tiny hz h hb hD hsmall).trans (le_add_of_nonneg_left (by positivity))
  | succ n ih =>
    by_cases ha : C ≤ r * b * log z
    · have hs : r ^ n * (r * b * log z) < C := by
        rw [pow_succ] at hstop
        convert hstop using 1
        ring
      have lo := ih (mul_pos hr hb)
        ((mul_le_of_le_one_left hb.le G.shrink.le).trans hb1) hs
      linarith only [lo, band_moment G hc hB hz h hb hb1 ha]
    have hD : b * log z ≤ C / r := by
      rw [le_div_iff₀ hr]
      linarith only [ha]
    exact (tiny hz h hb hD hsmall).trans (le_add_of_nonneg_left (by positivity))

/-- Relative discrepancy above the current mesh point. Only the cell containing
the query point contributes an endpoint error. -/
def Above (κ E b : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc b 1, κ * (x - b) - E ≤ M x - M b ∧
    M x - M b ≤ (κ + E) * (x - b) + E

private lemma extend_above (G : Grid κ E r) (hb : 0 < b) (hb1 : b ≤ 1)
    {M N : ℝ → ℝ} (hm : Monotone N) (hh : Above κ E b M)
    (hs : ∀ x, b ≤ x → N x - N b = M x - M b)
    (hlo : κ * (b - r * b) ≤ N b - N (r * b))
    (hhi : N b - N (r * b) ≤ (κ + E) * (b - r * b)) :
    Above κ E (r * b) N := by
  intro x hx
  obtain ⟨hl, hu⟩ := hx
  rcases le_total b x with h | h
  · obtain ⟨h₁, h₂⟩ := hh x ⟨h, hu⟩
    rw [← hs x h] at h₁ h₂
    constructor <;> linarith only [h₁, h₂, hlo, hhi]
  have he := G.pos
  have hk := G.dim
  have hr := G.ratio
  have hstep : κ * (b - r * b) = E / 2 * (r * b) := by
    linarith only [congrArg (· * b) G.step]
  have hcell : (κ + E) * (b - r * b) ≤ E := by
    linarith only [hstep, mul_le_of_le_one_right he.le hb1, mul_pos he (mul_pos hr hb)]
  constructor
  · have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right h (r * b)) hk.le
    linarith only [hm hl, h₂, hcell, mul_nonneg he.le (sub_nonneg.mpr (hl.trans h))]
  · linarith only [hm h, hhi, hcell, mul_nonneg (add_pos hk he).le (sub_nonneg.mpr hl)]

lemma fill_cell (G : Grid κ E r) (hb : 0 < b) (hb1 : b ≤ 1)
    (h : DataOK P g t) (hh : Above κ E b (mass P g t))
    (hd : mass P g t b - mass P g t (r * b) ≤ (κ + E) * (b - r * b)) :
    ∃ p u, p ∉ P ∧ (0 ≤ u ∧ u ≤ 1/2) ∧
      DataOK (insert p P) (put g p u) (put t p (r * b)) ∧
      Above κ E (r * b) (mass (insert p P) (put g p u) (put t p (r * b))) ∧
      ∀ x ≤ r * b, mass (insert p P) (put g p u) (put t p (r * b)) x = mass P g t x := by
  obtain ⟨p, hp⟩ := exists_nat_subset_range P
  have hn : p ∉ P := fun h' => (mem_range.mp (hp h')).false
  have ha := mul_pos G.ratio hb
  have hab := mul_lt_of_lt_one_left hb G.shrink
  let m := mass P g t b - mass P g t (r * b)
  let d := κ * (b - r * b)
  let u := (max d m - m) / (r * b)
  have hm : 0 ≤ m := sub_nonneg.mpr (h.mono hab.le)
  have he : d = E / 2 * (r * b) := by
    unfold d
    linarith only [congrArg (· * b) G.step]
  have hu : 0 ≤ u ∧ u ≤ 1/2 := by
    refine ⟨div_nonneg (sub_nonneg.mpr (le_max_right _ _)) ha.le, (div_le_iff₀ ha).mpr ?_⟩
    rw [sub_le_iff_le_add]
    exact max_le (by linarith only [he, mul_le_mul_of_nonneg_right G.small ha.le, hm])
      (by linarith only [ha])
  obtain ⟨hok, hmass⟩ := add_label h hn hu ⟨ha, hab.trans_le hb1⟩
  have hlow (x) (hx : x ≤ r * b) := (hmass x).trans
    (by rw [ite_eq_right hx.not_gt, zero_add] : _ = mass P g t x)
  refine ⟨p, u, hn, hu, hok, ?_, hlow⟩
  let N := mass (insert p P) (put g p u) (put t p (r * b))
  have htotal : N b - N (r * b) = max d m := by
    unfold N
    rw [hlow _ le_rfl, hmass b, ite_eq_left hab, show u * (r * b) = max d m - m
      from div_mul_cancel₀ _ ha.ne']
    unfold m
    ring
  refine extend_above G hb hb1 hok.mono hh ?_ ?_ ?_
  · intro x hx
    rw [hmass x, hmass b, ite_eq_left hab, ite_eq_left (hab.trans_le hx)]
    ring
  · exact (le_max_left d m).trans_eq htotal.symm
  · exact htotal.le.trans (max_le (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right G.pos.le) (sub_nonneg.mpr hab.le)) hd)

end
end LargeSieve.Fill
