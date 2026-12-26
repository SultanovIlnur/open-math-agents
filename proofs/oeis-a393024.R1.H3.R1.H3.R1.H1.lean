import OMAReductions.R_oeis_a393024_R1_H3_R1_H3_R1

-- Step oeis-a393024.R1.H3.R1.H3.R1.H1: vacuous window: q <= 300 contradicts the lower bound 9882673 on (a multiple of) q.

theorem OMA.solution : OMA.R_oeis_a393024_R1_H3_R1_H3_R1.H1 := by
  intro q r h0
  intros
  exfalso
  have hb : (300 : ℕ) < 9882673 := by decide +kernel
  omega
