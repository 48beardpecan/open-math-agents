import Mathlib.Data.Nat.Log

/-! Exact exponent intervals for the finite cutoff certificates in Erdős #1052. -/

namespace OMA.Erdos1052DyadicWindow

/-- The least strictly positive exponent whose candidate is at least z. -/
def firstExponent (d z : ℕ) : ℕ := (z / d).log2 + 1

/-- The candidate from a positive odd part and a power of two. -/
def candidate (d k : ℕ) : ℕ := 2 ^ k * d - 1

theorem firstExponent_le {d z k : ℕ} (hd : 0 < d) (hk : 1 ≤ k)
    (h : z ≤ candidate d k) : firstExponent d z ≤ k := by
  have hp : 0 < 2 ^ k * d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have hz : z < 2 ^ k * d := by
    unfold candidate at h
    omega
  have hl := (Nat.div_lt_iff_lt_mul hd).2 hz
  unfold firstExponent
  by_cases hzero : z / d = 0
  · simpa only [hzero, Nat.log2_zero, Nat.zero_add] using hk
  · exact Nat.succ_le_of_lt ((Nat.log2_lt hzero).2 hl)

theorem cutoff_le_first {d z : ℕ} (hd : 0 < d) :
    z ≤ candidate d (firstExponent d z) := by
  have hl : z / d < 2 ^ (firstExponent d z) := Nat.lt_log2_self
  have hm := (Nat.div_lt_iff_lt_mul hd).1 hl
  unfold candidate
  omega

theorem candidate_mono {d a b : ℕ} (h : a ≤ b) : candidate d a ≤ candidate d b := by
  unfold candidate
  exact Nat.sub_le_sub_right
    (Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2) h)) 1

theorem upperExponent_le {d H k : ℕ} (hd : 0 < d)
    (h : candidate d k ≤ H) : k ≤ ((H + 1) / d).log2 := by
  have hmul : 2 ^ k * d ≤ H + 1 := by
    unfold candidate at h
    omega
  have hm := (Nat.le_div_iff_mul_le hd).2 hmul
  have h0 : (H + 1) / d ≠ 0 := by
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  exact (Nat.le_log2 h0).2 hm

/-- Exactly the exponents to enumerate for a closed candidate interval. -/
theorem mem_window_iff {d z H k : ℕ} (hd : 0 < d) :
    1 ≤ k ∧ z ≤ candidate d k ∧ candidate d k ≤ H ↔
      firstExponent d z ≤ k ∧ k ≤ ((H + 1) / d).log2 := by
  constructor
  · rintro ⟨hk, hz, hH⟩
    exact ⟨firstExponent_le hd hk hz, upperExponent_le hd hH⟩
  · rintro ⟨hl, hu⟩
    refine ⟨by unfold firstExponent at hl; omega, (cutoff_le_first hd).trans (candidate_mono hl), ?_⟩
    have h0 : (H + 1) / d ≠ 0 := by
      intro h
      simp only [h, Nat.log2_zero] at hu
      unfold firstExponent at hl
      omega
    have hp := (Nat.le_log2 h0).1 hu
    have hm := (Nat.le_div_iff_mul_le hd).1 hp
    unfold candidate
    omega

end OMA.Erdos1052DyadicWindow

#print axioms OMA.Erdos1052DyadicWindow.mem_window_iff
