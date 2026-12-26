import OMAReductions.R_mse_3587363_R2_H4_R1_H2_R1

-- Step mse-3587363.R2.H4.R1.H2.R1.H1: vacuous window: n <= 300 contradicts the lower bound 15000 on (a multiple of) n.

theorem OMA.solution : OMA.R_mse_3587363_R2_H4_R1_H2_R1.H1 := by
  intro n p m e h0
  intros
  exfalso
  have hb : (300 : ℕ) < 15000 := by decide +kernel
  omega
