import LawCompact
import LawLaplace

/-! Existence of the limiting law by compactness of finite Bernoulli models. -/

open Real Finset Filter MeasureTheory
open scoped Topology

namespace LargeSieve

structure Law (κ : ℝ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, 0 ≤ x
  integrable : ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ
  transform : ∀ t : ℝ, (∫ x, exp (-t*x) ∂μ) = exp (κ * ∫ y in (0 : ℝ)..1, (exp (-t*y)-1)/y)

private theorem grid_prefix {κ : ℝ} (hκ : 1 ≤ κ) {m : ℕ} (hm : κ < m)
    (n : ℕ) (hn : 0 < (n : ℝ)) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ k ∈ Ico m n with ((k : ℕ) : ℝ) / n < x, κ / (k : ℝ) * (k / (n : ℝ))) - κ*x| ≤ (κ * m) / n := by
  have heq : (Ico m n).filter (fun k : ℕ => (k : ℝ) / n < x) = Ico m ⌈x*n⌉₊ := by
    ext k
    simp only [mem_filter, mem_Ico, div_lt_iff₀ hn, Nat.lt_ceil]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Nat.cast_lt.mp
      (h.2.trans_le (mul_le_of_le_one_left hn.le hx.2))⟩, h.2⟩⟩
  have hw (k : ℕ) (hk : k ∈ Ico m ⌈x*n⌉₊) : κ / (k : ℝ) * (k / (n : ℝ)) = κ / n := by
    have hk0 : 0 < (k : ℝ) := by linarith [Nat.cast_le (α := ℝ) |>.mpr (mem_Ico.mp hk).1]
    field_simp
  rw [heq, sum_congr rfl hw, sum_const, nsmul_eq_mul, Nat.card_Ico, abs_le]
  have hx0 := mul_nonneg hx.1 hn.le
  have hlo := Nat.le_ceil (x * n)
  have hhi := Nat.ceil_lt_add_one hx0
  generalize ⌈x*n⌉₊ = j at hlo hhi ⊢
  have hcount : -(m : ℝ) ≤ ((j - m : ℕ) : ℝ) - x*n ∧ ((j - m : ℕ) : ℝ) - x*n ≤ m := by
    by_cases h : m ≤ j
    · rw [Nat.cast_sub h]
      constructor <;> linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
      have hj : (j : ℝ) < m := by exact_mod_cast lt_of_not_ge h
      constructor <;> linarith
  constructor <;> field_simp <;> linarith only [hcount.1, hcount.2]

/-- On the auxiliary grid `k/n` each jump contributes `κ/n` to the weighted prefix.
Starting at `k = m` keeps all Bernoulli probabilities strictly below one. -/
theorem law_exists {κ : ℝ} (hκ : 1 ≤ κ) : ∃ μ, Law κ μ := by
  obtain ⟨m, hm⟩ := exists_nat_gt κ
  have hk0 : 0 < κ := zero_lt_one.trans_le hκ
  let P := fun n : ℕ => Ico m n
  let g := fun k : ℕ => κ / (k : ℝ)
  let y := fun n k : ℕ => (k : ℝ) / n
  let Y := fun i (d : Finset ℕ) => ∑ p ∈ d, y i p
  let a := fun i (d : Finset ℕ) => (∏ p ∈ P i, (1-g p)) * ∏ p ∈ d, g p / (1-g p)
  have hp (i p : ℕ) (h : p ∈ P i) : (κ : ℝ) < p := by
    exact hm.trans_le (Nat.cast_le.mpr (mem_Ico.mp h).1)
  have hg (i p : ℕ) (h : p ∈ P i) : g p < 1 :=
    (div_lt_one (hk0.trans (hp i p h))).mpr (hp i p h)
  have hprod (i : ℕ) (t : ℝ) : (∏ p ∈ P i, (1 - g p + g p * exp (-t * y i p))) =
      ∑ d ∈ (P i).powerset, a i d * exp (-t * Y i d) :=
    bernoulli_laplace_eq (P i) g (y i) (hg i) t
  have ha (i : ℕ) (d : Finset ℕ) (hd : d ∈ (P i).powerset) : 0 ≤ a i d ∧ 0 ≤ Y i d := by
    have hs := mem_powerset.mp hd
    constructor
    · refine mul_nonneg (prod_nonneg fun p h => sub_nonneg.mpr (hg i p h).le)
        (prod_nonneg fun p h => ?_)
      exact div_nonneg (by unfold g; positivity) (sub_nonneg.mpr (hg i p (hs h)).le)
    · exact sum_nonneg fun p _ => by unfold y; positivity
  have hs (i : ℕ) : (∑ d ∈ (P i).powerset, a i d) = 1 := by
    simpa using (hprod i 0).symm
  let L := fun t => exp (κ * ∫ y in (0 : ℝ)..1, (exp (-t*y) - 1) / y)
  suffices hL : ∀ t, Tendsto (fun i => ∑ d ∈ (P i).powerset, a i d * exp (-t * Y i d))
      atTop (𝓝 (L t)) by
    obtain ⟨μ, hμ, hsupp, h⟩ := exists_law_of_atomic_laplace
      (fun i => (P i).powerset) a Y ha hs L hL
    exact ⟨μ, hμ, hsupp, fun t => (h t).1, fun t => (h t).2⟩
  intro t
  have ht (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (bernoulli_laplace_of_prefix (κ := κ) P (fun _ => g) y (ht κ) (ht (κ * m)) ?_ t).congr'
    (Eventually.of_forall fun i => hprod i t)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  refine ⟨by positivity, ?_, ?_, grid_prefix hκ hm n hn⟩
  · intro k hk
    exact ⟨by unfold y; positivity, (div_lt_one hn).mpr (Nat.cast_lt.mpr (mem_Ico.mp hk).2)⟩
  · intro k hk
    have hk0 : 0 < (k : ℝ) := by linarith [hp n k hk]
    dsimp only [g, y]
    exact ⟨by positivity, le_of_eq (by field_simp)⟩

end LargeSieve
