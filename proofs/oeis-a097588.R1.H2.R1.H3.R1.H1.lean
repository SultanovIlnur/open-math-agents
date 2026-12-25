import OMAReductions.R_oeis_a097588_R1_H2_R1_H3_R1

-- Step oeis-a097588.R1.H2.R1.H3.R1.H1: vacuous (p <= 300 and 1000 < p).

theorem OMA.solution : OMA.R_oeis_a097588_R1_H2_R1_H3_R1.H1 := by
  intro p h1 _ h2
  exfalso
  omega
