import OMAReductions.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a338139.R1.H2.R1.H2.R1.H1.R1.H1: for each n in (450, 750] with n % 4 = 2, either
-- an explicit n = b + z^2 + w^2 refutes the hypothesis, or explicit x, y, z, w, k (found by a computer search) are given.

theorem OMA.solution : OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2 h3 h4
  interval_cases n
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 3, 21, Or.inl ⟨1, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 4, 21, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 10, 19, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 3, 21, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 5, 21, Or.inl ⟨1, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 13, 17, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 6, 21, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 9, 20, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 1, 22, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨256, 3, 15, Or.inl ⟨4, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 3, 22, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 11, 19, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨2, 4, 22, Or.inr (Or.inl rfl), by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 8, 21, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 5, 22, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨64, 3, 21, Or.inl ⟨3, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 15, 17, Or.inl ⟨1, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 11, 20, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 9, 21, Or.inl ⟨1, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 0, 23, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 2, 23, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 9, 21, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 10, 21, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 4, 23, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 15, 18, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 3, 23, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 14, 19, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨256, 9, 15, Or.inl ⟨4, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 6, 23, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 13, 20, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨5, 13, 20, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 1, 24, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 7, 23, Or.inl ⟨1, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 3, 24, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 15, 19, Or.inl ⟨1, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 8, 23, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨2, 14, 20, Or.inr (Or.inl rfl), by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 5, 24, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 11, 22, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨5, 11, 22, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 17, 18, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 16, 19, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨5, 16, 19, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 0, 25, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 2, 25, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨5, 2, 25, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 14, 21, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 4, 25, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨5, 4, 25, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 3, 25, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 13, 22, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 9, 24, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 6, 25, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 5, 25, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 15, 21, Or.inl ⟨1, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 12, 23, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 1, 26, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 15, 21, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 3, 26, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 8, 25, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨2, 4, 26, Or.inr (Or.inl rfl), by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 11, 24, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 5, 26, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨256, 3, 21, Or.inl ⟨4, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 15, 22, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 13, 23, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact ⟨4, 2, 13, 23, 5, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 9, 25, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 7, 26, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 0, 27, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 2, 27, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨16, 19, 19, Or.inl ⟨2, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 3, 27, Or.inl ⟨1, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨1, 4, 27, Or.inl ⟨0, by norm_num⟩, by norm_num⟩ h4
  · omega
  · omega
  · omega
  · exact absurd ⟨4, 11, 25, Or.inl ⟨1, by norm_num⟩, by norm_num⟩ h4
