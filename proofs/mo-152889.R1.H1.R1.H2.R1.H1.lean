import OMAReductions.R_mo_152889_R1_H1_R1_H2_R1

-- Step mo-152889.R1.H1.R1.H2.R1.H1: vacuous. The first two hypotheses bound n from both sides inconsistently.

theorem OMA.solution : OMA.R_mo_152889_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2
  exfalso
  omega
