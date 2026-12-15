import Covariance

/-! Two exact summations by parts before passing to a continuous model. -/
namespace LargeSieve
open Finset
noncomputable section

def trunc (M r x : ℝ) : ℝ := if x < r then M - x else 0

def gain (M r u x : ℝ) : ℝ :=
  u * (if x < r + (1 - u) / 2 then 1 else 0) -
    (trunc M r x - trunc M r (u + x))

def defect (A : Factors) (g t : ℕ → ℝ) (u y : ℝ) : ℝ :=
  (u * cdf A g t (y + (1-u)/2) - diffMean A g t u y)^2 /
    cdf A g t (y + (1-u)/2)

def charge (P : Factors) (g t : ℕ → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  mean (later P i) g t (fun x => defect (earlier P i) g t (t i) (r-x))

namespace Moment
variable {P : Factors} {g t : ℕ → ℝ} {r u : ℝ} {p : ℕ}

lemma erased (P : Factors) (p : ℕ) : P.erase p = later P p ∪ earlier P p := by
  ext q
  simp only [mem_erase, later, earlier, mem_union, mem_filter]
  grind

lemma split_at (hg : Good P g) (t : ℕ → ℝ) (p : ℕ) (f : ℝ → ℝ) :
    mean (P.erase p) g t f =
      mean (later P p) g t (fun x => mean (earlier P p) g t (fun y => f (x+y))) := by
  rw [erased]
  exact union (restrict hg (filter_subset _ _)) (disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp hx).2.asymm (mem_filter.mp hy).2) _ _

lemma diff_zero (hg : Good P g) (hu : 0 < u ∧ u ≤ 1) {y : ℝ}
    (hz : cdf P g t (y + (1-u)/2) = 0) : diffMean P g t u y = 0 := by
  have h : 0 ≤ diffMean P g t u y := by
    apply nonneg hg
    intro x
    unfold L
    split_ifs <;> linarith [hu.1]
  have h' : diffMean P g t u y ≤ (u + 1/2) * cdf P g t (y + (1-u)/2) := by
    rw [cdf, ← scale]
    apply mono hg
    intro x
    unfold L
    split_ifs <;> linarith [hu.1,hu.2]
  rw [hz, mul_zero] at h'
  exact le_antisymm h' h

lemma complete (hg : Good P g) (hu : 0 < u ∧ u ≤ 1) (t : ℕ → ℝ) (y : ℝ) :
    projLoss P g t u y = 2 * u * diffMean P g t u y -
      u ^ 2 * cdf P g t (y + (1-u)/2) + defect P g t u y := by
  unfold defect projLoss
  by_cases hz : cdf P g t (y + (1-u)/2) = 0
  · rw [hz, diff_zero hg hu hz]
    simp
  have alg (m F : ℝ) (hne : F ≠ 0) :
      m^2 / F = 2*u*m - u^2*F + (u*F-m)^2 / F := by
    field_simp
    ring
  exact alg _ _ hz

lemma erased_charge (hg : Good P g) (ht : 0 < t p ∧ t p ≤ 1) (r : ℝ) :
    mean (later P p) g t (fun x => projLoss (earlier P p) g t (t p) (r-x)) =
    2 * t p * mean (P.erase p) g t (fun x => L (r-x) - L (r-(t p + x))) -
      t p ^ 2 * cdf (P.erase p) g t (r + (1-t p)/2) + charge P g t r p := by
  have hA : Good (earlier P p) g := restrict hg (filter_subset _ _)
  simp_rw [complete hA ht]
  rw [add, sub, scale, scale, charge, cdf, split_at hg, split_at hg]
  congr 3
  · unfold diffMean
    congr 1
    funext x
    congr 1
    funext y
    rw [show r-x-y = r-(x+y) by ring, show r-x-t p-y = r-(t p+(x+y)) by ring]
  · unfold cdf
    congr 1
    funext x
    congr 1
    funext y
    split_ifs <;> linarith

lemma square_identity (M r x : ℝ) :
    L (r-x)^2 = 2 * ((M-x) * L (r-x)) - (M-x) * trunc M r x +
      (r + 1/2 - M)^2 * (if x < r then 1 else 0) := by
  simp only [L, trunc, sub_pos]
  split <;> ring

theorem reduction (hg : Good P g) (ht : ∀ p ∈ P, 0 < t p ∧ t p < 1) (r : ℝ) :
    phi P g t r = (r + 1/2 - center P g t)^2 * cdf P g t r +
      (∑ p ∈ P, varWeight g p * t p *
        mean (P.erase p) g t (gain (center P g t) r (t p))) -
      ∑ p ∈ P, varWeight g p * charge P g t r p := by
  unfold phi
  simp_rw [square_identity (center P g t)]
  rw [add, sub, scale, scale, covariance hg, covariance hg]
  unfold cdf
  rw [mul_sum, ← sum_sub_distrib, add_comm]
  conv_lhs => rw [add_sub_assoc, ← sum_sub_distrib]
  conv_rhs => rw [add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [erased_charge hg (p := i) ⟨(ht i hi).1, (ht i hi).2.le⟩, cdf]
  unfold gain varWeight
  conv_rhs => rw [sub, scale]
  ring

end Moment
end
end LargeSieve
