import OMAReductions.R_Erdos287_erdos_287_R3_H4_R1

-- Step Erdos287.erdos_287.R3.H4.R1.H1: vacuous, since B ≤ 338 gives 1000 B ≤ 338000 ≤ 1059 * 2 ^ 10835.

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3_H4_R1.H1 := by
  intro B _ h2 h3
  exfalso
  have h : 2 ^ 9 ≤ 2 ^ 10835 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  generalize 2 ^ 10835 = T at h h3
  norm_num at h
  omega
