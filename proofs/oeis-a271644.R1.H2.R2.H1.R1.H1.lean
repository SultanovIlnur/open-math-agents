import OMAReductions.R_oeis_a271644_R1_H2_R2_H1_R1

-- Step oeis-a271644.R1.H2.R2.H1.R1.H1: p = 40 s + 31 or 40 s + 39 with s in [250, 274]; composites refuted by
-- norm_num, and for each prime explicit w, x, y, z (found by a computer search) with w x + 2 x y + 2 y z = r^2.

theorem OMA.solution : OMA.R_oeis_a271644_R1_H2_R2_H1_R1.H1 := by
  intro p h1 h2 h3 h4
  rcases h4 with h4 | h4
  · obtain ⟨s, rfl⟩ : ∃ s, p = 40 * s + 31 := ⟨p / 40, by omega⟩
    have hs1 : 250 ≤ s := by omega
    have hs2 : s ≤ 274 := by omega
    interval_cases s
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact ⟨3, 38, 3, 93, by norm_num, by norm_num, ⟨30, by norm_num⟩⟩
    · exact ⟨5, 6, 17, 99, by norm_num, by norm_num, ⟨60, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact ⟨1, 15, 21, 98, by norm_num, by norm_num, ⟨69, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact ⟨1, 70, 69, 27, by norm_num, by norm_num, ⟨116, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact ⟨3, 51, 86, 25, by norm_num, by norm_num, ⟨115, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact ⟨1, 22, 101, 5, by norm_num, by norm_num, ⟨74, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact ⟨1, 25, 2, 101, by norm_num, by norm_num, ⟨23, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
  · obtain ⟨s, rfl⟩ : ∃ s, p = 40 * s + 39 := ⟨p / 40, by omega⟩
    have hs1 : 250 ≤ s := by omega
    have hs2 : s ≤ 274 := by omega
    interval_cases s
    · exact ⟨1, 1, 46, 89, by norm_num, by norm_num, ⟨91, by norm_num⟩⟩
    · exact ⟨1, 58, 33, 75, by norm_num, by norm_num, ⟨94, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact ⟨3, 50, 75, 45, by norm_num, by norm_num, ⟨120, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact ⟨1, 26, 79, 59, by norm_num, by norm_num, ⟨116, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact ⟨1, 9, 26, 99, by norm_num, by norm_num, ⟨75, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact ⟨1, 2, 103, 5, by norm_num, by norm_num, ⟨38, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact ⟨1, 39, 21, 94, by norm_num, by norm_num, ⟨75, by norm_num⟩⟩
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h3 (by norm_num)
