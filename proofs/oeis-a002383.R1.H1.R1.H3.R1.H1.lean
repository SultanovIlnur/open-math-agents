import OMAReductions.R_oeis_a002383_R1_H1_R1_H3_R1

-- Step oeis-a002383.R1.H1.R1.H3.R1.H1: vacuous window: p <= 300 contradicts the lower bound 1000000000000000 on (a multiple of) p.

theorem OMA.solution : OMA.R_oeis_a002383_R1_H1_R1_H3_R1.H1 := by
  intro p b c q r h0
  intros
  exfalso
  have hb : (300 : ℕ) < 1000000000000000 := by decide +kernel
  omega
