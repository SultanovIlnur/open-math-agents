import OMAReductions.R_oeis_a092938_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a092938.R1.H2.R1.H2.R1.H2.R1.H1: vacuous (q <= 300 and 2*10^18 < q).

theorem OMA.solution : OMA.R_oeis_a092938_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q h1 _ h2
  exfalso
  omega
