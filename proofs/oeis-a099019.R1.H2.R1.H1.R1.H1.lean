import OMAReductions.R_oeis_a099019_R1_H2_R1_H1_R1

-- Step oeis-a099019.R1.H2.R1.H1.R1.H1: vacuous. The first two hypotheses are contradictory bounds on the same variable.

theorem OMA.solution : OMA.R_oeis_a099019_R1_H2_R1_H1_R1.H1 := by
  intro v h1 h2
  exfalso
  omega
