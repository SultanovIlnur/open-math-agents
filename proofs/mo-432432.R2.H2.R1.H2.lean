import OMAReductions.R_mo_432432_R2_H2_R1

-- Step mo-432432.R2.H2.R1.H2: vacuous. The first two hypotheses are contradictory bounds on the same variable.

theorem OMA.solution : OMA.R_mo_432432_R2_H2_R1.H2 := by
  intro v h1 h2
  exfalso
  omega
