import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H1_R1

-- Step Erdos288.erdos_288.R3.H2.R3.H2.R1.H1.R1.H1: one prime works for the whole window: p = 65789 ≤ 65789 and
-- 3 p > 2 · 66789.

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H1_R1.H1 := by
  intro b h1 h2
  exact ⟨65789, by norm_num, by omega, by omega⟩
