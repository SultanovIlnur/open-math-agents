import OMAReductions.R_oeis_a339883_R3_H2_R1

-- Step oeis-a339883.R3.H2.R1.H1: finite window x <= 300: the only starts are 72 and 216, both multiples of 3 (kernel check per case).

theorem OMA.solution : OMA.R_oeis_a339883_R3_H2_R1.H1 := by
  intro x hx h _
  unfold OMA.S_oeis_a339883.IsStart at h
  interval_cases x <;> revert h <;> decide +kernel
