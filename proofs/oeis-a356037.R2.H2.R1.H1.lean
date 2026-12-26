import OMAReductions.R_oeis_a356037_R2_H2_R1

-- Step oeis-a356037.R2.H2.R1.H1: vacuous window: k <= 300 contradicts the lower bound 7023 on (a multiple of) k.

theorem OMA.solution : OMA.R_oeis_a356037_R2_H2_R1.H1 := by
  intro k n h0
  intros
  exfalso
  have hb : (300 : ℕ) < 7023 := by decide +kernel
  omega
