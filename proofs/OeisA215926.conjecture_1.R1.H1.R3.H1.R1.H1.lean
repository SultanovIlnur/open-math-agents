import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R3_H1_R1

-- Step OeisA215926.conjecture_1.R1.H1.R3.H1.R1.H1: finite window n <= 300: each case decided by the kernel (sigma computed from the divisor list).

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R3_H1_R1.H1 := by
  intro n hn
  interval_cases n <;> decide +kernel
