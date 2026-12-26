import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1_H2_R1

-- Step LebesgueNagell.lebesgue_nagell.R2.H1.R1.H2.R1.H2.R1.H1: vacuous. The first two hypotheses are contradictory bounds on the same variable.

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro v h1 h2
  exfalso
  omega
