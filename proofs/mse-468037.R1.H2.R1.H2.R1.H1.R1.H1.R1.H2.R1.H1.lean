import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step mse-468037.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: vacuous window: q <= 300 contradicts the lower bound 1009 on (a multiple of) q.

theorem OMA.solution : OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro q m h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1009 := by decide +kernel
  omega
