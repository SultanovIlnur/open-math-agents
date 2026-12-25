import OMAReductions.R_oeis_a283273_R1_H2_R2_H1_R1

-- Step oeis-a283273.R1.H2.R2.H1.R1.H1: for each n in (300, 600] with n % 4 ≠ 0 and n % 8 ≠ 7, explicit integers
-- s, t, a, b (found by a computer search) with s = t^2 or s = 2 t^2 and 14 n = s^2 + 3 a^2 + 2 a b + 5 b^2.

theorem OMA.solution : OMA.R_oeis_a283273_R1_H2_R2_H1_R1.H1 := by
  intro n h1 h2 h3 h4
  interval_cases n
  · exact ⟨4, 2, 29, -25, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 13, -30, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 26, -27, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 39, -10, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 39, -5, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 30, -25, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -19, -22, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 22, -29, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 38, -16, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 35, -21, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨8, 2, 27, -27, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 39, -14, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 12, -31, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -23, -20, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 7, -31, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 15, -31, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 21, -30, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 4, -31, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨16, 4, -6, -28, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 25, -29, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 18, -31, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨4, 2, 40, -14, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨2, 1, 41, -7, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -29, -16, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 1, -31, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨4, 2, -7, -29, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 24, -30, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨2, 1, 21, -31, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 6, -32, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 31, -27, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 39, -19, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 17, -32, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, -2, -31, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 3, -32, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, -9, -29, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, -18, -25, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 41, -16, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨2, 1, 35, -25, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨0, 0, -26, -20, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 11, -33, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 14, -33, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 0, -32, Or.inr (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 30, -29, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 43, -8, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 17, -33, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 26, -31, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 23, -32, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 34, -27, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, -14, -28, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨4, 2, 31, -29, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 43, -3, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -37, -10, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨2, 1, -7, -31, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 13, -34, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 39, -23, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 22, -33, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 16, -34, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 42, -19, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 5, -34, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 29, -31, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 33, -29, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 19, -34, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 44, -15, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨4, 2, -6, -32, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, -43, -1, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 25, -33, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -29, -20, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 10, -35, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -17, -28, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 37, -27, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 7, -35, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -21, -26, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 18, -35, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -1, -34, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, -31, -19, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 4, -35, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨8, 2, 44, -18, Or.inr (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 28, -33, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 46, -12, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 21, -35, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 36, -29, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 31, -32, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨2, 1, 1, -35, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 15, -36, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨4, 2, -27, -23, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, -13, -31, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 27, -34, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 24, -35, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -11, -32, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, -1, -35, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 46, -17, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 47, -6, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 40, -27, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 39, -28, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 35, -31, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 47, -15, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, -24, -26, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 14, -37, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 34, -32, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 9, -37, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 17, -37, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 48, -8, Or.inr (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 6, -37, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨4, 2, 46, -20, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 47, -1, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 20, -37, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 44, -24, Or.inr (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 46, -21, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 26, -36, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 3, -37, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨4, 2, -27, -25, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 43, -26, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 44, -25, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 11, -38, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, -7, -35, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨4, 2, 1, -37, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 8, -38, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 0, -37, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 42, -28, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 25, -37, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨8, 2, 31, -35, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 5, -38, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 32, -35, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -27, -26, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 49, -17, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, -48, -1, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, -12, -34, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, -38, -17, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 41, -30, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 13, -39, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, -23, -29, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -33, -22, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 3, 14, -39, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 25, -38, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 19, -39, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, -46, -7, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 47, -24, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨2, 1, 21, -39, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 51, -8, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 51, -13, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 35, -35, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 40, -32, Or.inr (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 50, -19, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -19, -32, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 31, -37, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 24, -39, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 15, -40, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, -48, -5, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 18, -40, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, -13, -35, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 52, -11, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 7, -40, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, -8, -37, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 21, -40, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨4, 2, 37, -35, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 27, -39, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -47, -8, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, -26, -29, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨8, 2, 22, -40, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨4, 2, -9, -37, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, 34, -37, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 24, -40, Or.inr (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 12, -41, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 53, -10, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, -41, -17, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, 9, -41, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 52, -2, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 20, -41, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, -22, -32, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨4, 2, 7, -41, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, -11, -37, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 41, -34, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨18, 3, -9, -37, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 46, -30, Or.inr (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 23, -41, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨0, 0, -49, -7, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, -9, -38, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, -36, -23, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 54, -8, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 53, -19, Or.inl (by norm_num), by norm_num⟩
  · omega
  · exact ⟨4, 2, 25, -41, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 17, -42, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 1, 26, -41, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨1, 1, 45, -32, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨2, 1, 1, -41, Or.inr (by norm_num), by norm_num⟩
  · omega
  · exact ⟨1, 1, -18, -35, Or.inl (by norm_num), by norm_num⟩
  · exact ⟨0, 0, 36, -38, Or.inl (by norm_num), by norm_num⟩
  · omega
  · omega
