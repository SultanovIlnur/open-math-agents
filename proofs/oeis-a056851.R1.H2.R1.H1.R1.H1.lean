import OMAReductions.R_oeis_a056851_R1_H2_R1_H1_R1

-- Step oeis-a056851.R1.H2.R1.H1.R1.H1: vacuous: no n <= 300 satisfies the congruences (n mod 128, 9, 5, 7) of the window.

theorem OMA.solution : OMA.R_oeis_a056851_R1_H2_R1_H1_R1.H1 := by
  intro n k hn hk hodd hmod h9 h5 h7
  exfalso
  interval_cases n <;> omega
