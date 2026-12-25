import OMAReductions.R_oeis_a006521_R1_H1_R1_H3_R1

-- Step oeis-a006521.R1.H1.R1.H3.R1.H1: vacuous. No p in (50000, 51000] with p % 8 = 3 has p^2 | 2^(p-1) - 1 (all 125 checked by decide +kernel).

private theorem no_wieferich : ∀ q, q < 1000 → (50001 + q) % 8 = 3 →
    ¬ (50001 + q) ^ 2 ∣ 2 ^ (50001 + q - 1) - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006521_R1_H1_R1_H3_R1.H1 := by
  intro p h1 h2 _ h3 h4
  exfalso
  have hk := no_wieferich (p - 50001) (by omega)
  rw [show 50001 + (p - 50001) = p by omega] at hk
  exact hk h3 h4
