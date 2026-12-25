import OMAReductions.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA7918.conjecture2.R1.H2.R1.H2.R1.H2.R1.H1: vacuous window; p ≤ 300 contradicts 3000 < p.

theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p h1 _ _ _ hk
  exfalso
  omega
