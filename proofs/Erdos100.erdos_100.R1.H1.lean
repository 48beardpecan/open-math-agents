import OMAReductions.R_Erdos100_erdos_100_R1

-- The bounded-diameter witness is compared directly after clearing the positive denominator.
theorem OMA.solution : OMA.R_Erdos100_erdos_100_R1.H1 := by
  rintro ⟨K, N, hK, h⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / K, by positivity, Filter.eventually_atTop.mpr ⟨N, fun n hn A hA hsep => ?_⟩⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := h n hn A hA hsep
  rw [gt_iff_lt, one_div_mul_eq_div, div_lt_iff₀ hKpos, mul_comm]
  exact hpq.trans_le (mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq) hKpos.le)
