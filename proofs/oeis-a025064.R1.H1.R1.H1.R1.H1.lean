import OMAReductions.R_oeis_a025064_R1_H1_R1_H1_R1

-- Step oeis-a025064.R1.H1.R1.H1.R1.H1: vacuous window; p ≤ 300 contradicts 1848 < 2 p - 1.

theorem OMA.solution : OMA.R_oeis_a025064_R1_H1_R1_H1_R1.H1 := by
  intro p h1 _ hk
  exfalso
  omega
