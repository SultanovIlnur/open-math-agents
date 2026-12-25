import OMAReductions.R_mo_487119_R2_H2_R1

-- Step mo-487119.R2.H2.R1.H1: the only odd k ≤ 300 (k ≠ 1, 5) with finalB k = k are 3, 7, 37, 211, 271
-- (computed by decide +kernel), and for each of them k, 2k - 1, 3k - 2 are prime.

theorem OMA.solution : OMA.R_mo_487119_R2_H2_R1.H1 := by
  intro k h1 h2 h3 h4 h5
  interval_cases k
  · omega
  · exact absurd rfl h3
  · omega
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact absurd rfl h4
  · omega
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
  · exact absurd h5 (by decide +kernel)
  · omega
