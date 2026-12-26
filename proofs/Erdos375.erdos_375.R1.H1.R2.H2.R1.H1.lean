import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H2_R1

-- Step Erdos375.erdos_375.R1.H1.R2.H2.R1.H1: vacuous window: p <= 300 contradicts the lower bound 10 ^ 18 on (a multiple of) p.

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R2_H2_R1.H1 := by
  intro p q h0
  intros
  exfalso
  have hb : (300 : ℕ) < 10 ^ 18 := by decide +kernel
  omega
