import OMAReductions.R_oeis_a066674_R1_H1_R1_H2_R1

-- Step oeis-a066674.R1.H1.R1.H2.R1.H1: vacuous (p <= 300 and 3073 <= p).

theorem OMA.solution : OMA.R_oeis_a066674_R1_H1_R1_H2_R1.H1 := by
  intro p h1 _ h2
  exfalso
  omega
