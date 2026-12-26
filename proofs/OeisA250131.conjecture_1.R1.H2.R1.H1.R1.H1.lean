import OMAReductions.R_OeisA250131_conjecture_1_R1_H2_R1_H1_R1

-- Step OeisA250131.conjecture_1.R1.H2.R1.H1.R1.H1: vacuous window: n <= 300 contradicts the lower bound 2036162 on (a multiple of) n.

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro n p e h0
  intros
  exfalso
  have hb : (300 : ℕ) < 2036162 := by decide +kernel
  omega
