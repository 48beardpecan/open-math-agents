import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1

/-! Compare the terms with the inverse square of the logarithmic scale. -/

open Real Filter in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H2 := by
  intro c η hc hη
  have H : Tendsto (fun j : ℕ => log (j * log 4)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_nat_pow_inv.2 one_lt_two).mul_right ((log 4)^2)⁻¹) ?_
  filter_upwards [eventually_gt_atTop 0, H.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hη).comp H).eventually_ge_atTop (2/c)] with j hj hL hp
  have hx : 0 < (j : ℝ) * log 4 := by positivity
  rw [norm_of_nonneg (exp_pos _).le, log_pow, ← mul_inv, ← mul_pow,
    ← exp_log (pow_pos hx 2), ← exp_neg, log_pow, exp_le_exp, rpow_add hL, rpow_one]
  dsimp at hp
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hp) hL.le]

