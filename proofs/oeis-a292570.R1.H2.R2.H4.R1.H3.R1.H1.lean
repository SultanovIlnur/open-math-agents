import OMAReductions.R_oeis_a292570_R1_H2_R2_H4_R1_H3_R1

-- Step oeis-a292570.R1.H2.R2.H4.R1.H3.R1.H1: vacuous (N <= 300 and 10^10 <= N).

theorem OMA.solution : OMA.R_oeis_a292570_R1_H2_R2_H4_R1_H3_R1.H1 := by
  intro N h1 h2
  exfalso
  have : (300 : ℕ) < 10 ^ 10 := by norm_num
  omega
