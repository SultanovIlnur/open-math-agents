import OMAReductions.R_OeisA7406_conjecture_R2_H2_R1_H1_R1

-- Step OeisA7406.conjecture.R2.H2.R1.H1.R1.H1: vacuous window: p <= 300 contradicts the lower bound 2047 on (a multiple of) p.

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro p t r h0
  intros
  exfalso
  have hb : (300 : ℕ) < 2047 := by decide +kernel
  omega
