import OMAReductions.R_oeis_a360821_R1_H2_R1_H2_R1

-- Step oeis-a360821.R1.H2.R1.H2.R1.H1: vacuous window: a <= 300 contradicts the lower bound 887 on (a multiple of) a.

theorem OMA.solution : OMA.R_oeis_a360821_R1_H2_R1_H2_R1.H1 := by
  intro a b h0
  intros
  exfalso
  have hb : (300 : ℕ) < 887 := by decide +kernel
  omega
