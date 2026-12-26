import OMAReductions.R_OeisA2426_conjecture_R1_H2_R3_H2_R1

-- Step OeisA2426.conjecture.R1.H2.R3.H2.R1.H1: for n = 4 the central trinomial coefficient is a 4 = 19, and 19 % 16 = 3.

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R3_H2_R1.H1 := by
  intro n _ _ _ _ h
  subst h
  decide
