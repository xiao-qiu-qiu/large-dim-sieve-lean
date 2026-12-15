import PreParam
import PreTransfer

/-! FirstHit §6. Removing the divisor weight by a preliminary sieve. -/
namespace LargeSieve
open Finset Real Pre

theorem unweight {κ B s ρ : ℝ} (hκ : 1 ≤ κ) (hB : 0 ≤ B) (hs : 1 < s)
    (hl : Lower remainder κ B s ρ) : Lower R₁ κ B (s + 1/κ) ρ := by
  obtain ⟨Z, δ, hδ, lower⟩ := hl
  obtain ⟨t, m, L, ht, hT, hL, hm, he⟩ := parameters (B := B) hκ (half_pos hδ)
  let N := ⌈L⌉₊ * ⌈s⌉₊
  have hN : s * L ≤ N := by
    rw [mul_comm, Nat.cast_mul]
    exact mul_le_mul (Nat.le_ceil L) (Nat.le_ceil s) (zero_le_one.trans hs.le) (Nat.cast_nonneg _)
  have h₄ := pow_pos (by norm_num : (0 : ℝ) < 4) N
  refine ⟨max Z ((2 : ℝ) ^ L), δ / 2 / 4 ^ N, div_pos (half_pos hδ) h₄,
    fun z hz g hg Ω a w hits X hw hX hr => ?_⟩
  obtain ⟨hZ, hzL⟩ := max_le_iff.mp hz
  obtain ⟨y, hy, hyz, hlog, hc⟩ := cutoff hκ hL hm hzL
  let P := primes y
  let Q := band z y
  have hκ₀ := zero_le_one.trans hκ
  have hP : 0 < V P g := Pre.V_pos fun p hp => hg.1 p (primes_mono hyz hp)
  have hQ : 0 < V Q g := Pre.V_pos fun p hp => hg.1 p (mem_filter.mp hp).1
  have hscale : X * V P g * V Q g = X * V (primes z) g := by
    rw [V_split hyz, mul_assoc]
  have hmodel := normalize (mul_pos hX hP).le hQ
    (band_dim hκ₀ hB hg hy hyz le_rfl hlog.le) (loss_nonneg (cap_pos hB).le t m) he
  rw [hscale] at hmodel
  have herr := mul_le_mul_of_nonneg_left hr h₄.le
  rw [← mul_assoc, mul_div_cancel₀ _ h₄.ne'] at herr
  have htotal := (transfer (hits := hits) hκ₀ hB hg ht hT hy hyz hlog hc hN hw hX.le).trans
    (add_le_add hmodel herr)
  rw [← add_mul, add_halves] at htotal
  have hscale' : X * V P g * V (primes z) (cut P g) = X * V (primes z) g := by
    rw [cut_V hyz]
    exact hscale
  rw [← hscale'] at htotal ⊢
  rw [← cut_survivors a w hits hyz]
  exact lower z hZ (cut P g) (cut_dim hg P) Ω (sift a hits P) w hits (X * V P g)
    (fun x hx => hw x (mem_filter.mp hx).1) (mul_pos hX hP) htotal

end LargeSieve
