import OMAReductions.R_oeis_a373444_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a373444.R1.H2.R1.H2.R1.H2.R1.H1: vacuous (n <= 300 and 10^8 <= n).

theorem OMA.solution : OMA.R_oeis_a373444_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  exfalso
  have : (300 : ℕ) < 10 ^ 8 := by norm_num
  omega
