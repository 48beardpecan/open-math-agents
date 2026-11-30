import OMAReductions.R_Erdos10_erdos_10_R1
import Mathlib

/-! Pad the odd predecessor by the zeroth power in the even case. -/
theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1.H1 := by
  rintro ⟨k, N, hN⟩
  refine ⟨k + 1, Filter.eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩⟩
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ho
  · obtain ⟨p, hp, S, hS, heq⟩ := hN (n - 1) (by omega) ⟨r - 1, by omega⟩
    refine ⟨p, S.val + {0}, hp, ?_, ?_⟩
    · simpa using Nat.succ_le_succ hS
    · simp
      omega
  · obtain ⟨p, hp, S, hS, heq⟩ := hN n (by omega) ho
    exact ⟨p, S.val, hp, hS.trans (Nat.le_succ _), by simpa [← Finset.sum_eq_multiset_sum] using heq.symm⟩
