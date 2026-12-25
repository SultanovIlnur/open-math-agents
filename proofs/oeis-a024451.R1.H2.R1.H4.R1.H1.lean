import OMAReductions.R_oeis_a024451_R1_H2_R1_H4_R1

-- Step oeis-a024451.R1.H2.R1.H4.R1.H1: vacuous (r <= 300 and 1000000 < r).

theorem OMA.solution : OMA.R_oeis_a024451_R1_H2_R1_H4_R1.H1 := by
  intro r h1 _ h2
  exfalso
  omega
