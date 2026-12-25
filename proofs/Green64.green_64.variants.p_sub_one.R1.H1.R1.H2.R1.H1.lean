import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1

-- Step Green64.green_64.variants.p_sub_one.R1.H1.R1.H2.R1.H1: q = 359 works for every N <= 300 (359 and 719 are prime).

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1.H1 := by
  intro N hN
  exact Or.inl ⟨359, by omega, by norm_num, by norm_num, by norm_num⟩
