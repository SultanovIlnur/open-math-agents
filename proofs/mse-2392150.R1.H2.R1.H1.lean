import OMAReductions.R_mse_2392150_R1_H2_R1

-- Step mse-2392150.R1.H2.R1.H1: vacuous (n <= 300 and 1408 <= n).

theorem OMA.solution : OMA.R_mse_2392150_R1_H2_R1.H1 := by
  intro n h1 _ h2
  exfalso
  omega
