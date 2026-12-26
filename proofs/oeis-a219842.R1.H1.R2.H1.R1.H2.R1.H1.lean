import OMAReductions.R_oeis_a219842_R1_H1_R2_H1_R1_H2_R1

-- Step: the window is empty, since n ≤ 301 and 1000000 < n cannot both hold.

theorem OMA.solution : OMA.R_oeis_a219842_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n _ h1 h2 _
  exact absurd h2 (by omega)
