import OMAReductions.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1

-- Step OeisA229969.conjecture_3b.R2.H1.R1.H1.R1.H1: for each n in (3, 303] divisible by 3, explicit x, y, z (found by
-- a computer search) with 2 y + 1, 2 z + 1 and 2 x y z + 1 all prime; the last makes the minFac bound immediate.

theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1.H1 := by
  intro n h1 h2 h3
  interval_cases n
  · omega
  · omega
  · exact ⟨1, 2, 3, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 5, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 9, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 15, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 18, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 18, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 23, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 26, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 26, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 35, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 39, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 8, 36, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 21, 26, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 48, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 14, 39, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 50, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 56, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 56, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 9, 56, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 63, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 69, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 69, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 36, 41, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 78, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 8, 75, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 83, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 83, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 86, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 89, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 95, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 99, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 99, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 105, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 105, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 44, 69, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 114, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 8, 111, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 26, 96, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 120, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 125, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 128, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 131, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 135, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 134, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 138, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 11, 135, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 146, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 146, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 153, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 153, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 155, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 9, 155, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 165, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 168, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 18, 155, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 173, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 174, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 176, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 183, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 183, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 189, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 11, 183, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 191, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 11, 189, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 200, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 8, 198, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 11, 198, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 96, 116, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 26, 189, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 215, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 219, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 221, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 96, 131, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 224, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 230, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 233, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 233, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 21, 221, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 14, 231, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 245, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 249, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 11, 243, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 36, 221, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 254, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 18, 245, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 260, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 8, 261, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 11, 261, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 273, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 5, 273, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 278, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 11, 273, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 288, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 8, 285, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 293, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 3, 296, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 300, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by rw [Nat.Prime.minFac_eq (by norm_num)]; norm_num⟩
