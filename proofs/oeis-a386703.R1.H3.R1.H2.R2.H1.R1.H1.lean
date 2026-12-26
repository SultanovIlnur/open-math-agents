import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R2_H1_R1

-- Step oeis-a386703.R1.H3.R1.H2.R2.H1.R1.H1: vacuous window: n <= 300 contradicts the lower bound 4096 on (a multiple of) n.

theorem OMA.solution : OMA.R_oeis_a386703_R1_H3_R1_H2_R2_H1_R1.H1 := by
  intro n a m h0
  intros
  exfalso
  have hb : (300 : ℕ) < 4096 := by decide +kernel
  omega
