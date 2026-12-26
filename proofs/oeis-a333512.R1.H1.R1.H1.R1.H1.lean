import OMAReductions.R_oeis_a333512_R1_H1_R1_H1_R1

-- Step oeis-a333512.R1.H1.R1.H1.R1.H1: vacuous window. b >= 6 gives (b + 3)^4 >= 9^4 = 6561 > 300 >= n,
-- against the hypothesis (b + 3)^4 <= n.

theorem OMA.solution : OMA.R_oeis_a333512_R1_H1_R1_H1_R1.H1 := by
  intro n b hn _ hb h4 _
  exfalso
  have h9 : 9 ^ 4 ≤ (b + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have := le_trans h9 (le_trans h4 hn)
  norm_num at this
