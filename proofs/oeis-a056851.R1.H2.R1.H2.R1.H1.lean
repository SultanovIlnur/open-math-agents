import OMAReductions.R_oeis_a056851_R1_H2_R1_H2_R1

-- Step oeis-a056851.R1.H2.R1.H2.R1.H1: the only n <= 300 meeting the congruences is n = 1, and 1^3 - 1 = 0 is not a factorial.

theorem OMA.solution : OMA.R_oeis_a056851_R1_H2_R1_H2_R1.H1 := by
  intro n k hn hk hodd hmod h9 h5 h7 heq
  have hpos := Nat.factorial_pos k
  interval_cases n <;> first | omega | (norm_num at heq; omega)
