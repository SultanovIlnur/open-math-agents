import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1

-- Step OeisA103662.conjecture.variants.a_40.R1.H1.R1.H1.R1.H1: vacuous window: k <= 300 contradicts the lower bound 1024 on (a multiple of) k.

theorem OMA.solution : OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1.H1 := by
  intro k s h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1024 := by decide +kernel
  omega
