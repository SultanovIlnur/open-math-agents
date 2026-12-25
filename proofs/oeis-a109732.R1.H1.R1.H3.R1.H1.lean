import OMAReductions.R_oeis_a109732_R1_H1_R1_H3_R1

-- Step oeis-a109732.R1.H1.R1.H3.R1.H1: for each n in [18, 318] with n % 4 = 1 the number of steps after which
-- the orbit drops below n (computed offline, checked by decide +kernel).

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a109732_R1_H1_R1_H3_R1.H1 := by
  intro n h1 h2 h3
  interval_cases n
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨16, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨19, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨16, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨29, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨21, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨16, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨21, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨70, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨24, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨19, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨24, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨16, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨21, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨65, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨60, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨34, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨21, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨16, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨68, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · omega
