import OMAReductions.R_Erdos396_erdos_396_R1

/-! The witness for five factors also works for every shorter product. -/

set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1.H1 := by
  intro k hk
  refine ⟨45153, (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (m := 5) (by omega))).trans ?_⟩
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by decide),
    Nat.factorial_eq_factorialBinarySplitting]
  decide +kernel

