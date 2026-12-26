import OMAReductions.R_oeis_a383131_R1_H3_R1_H1_R1

-- Step oeis-a383131.R1.H3.R1.H1.R1.H1: vacuous. The first two hypotheses bound t from both sides inconsistently.

theorem OMA.solution : OMA.R_oeis_a383131_R1_H3_R1_H1_R1.H1 := by
  intro t h1 h2
  exfalso
  omega
