import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H2_R1

-- Step OeisA1146.conjecture.R2.H2.R1.H2.R1.H2.R1.H1: vacuous. 1 < k gives 0 < k - 1, and 65535 ∣ k - 1 then forces 65535 <= k - 1,
-- contradicting k <= 300.

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k t hk _ h1 _ _ h6
  exfalso
  omega
