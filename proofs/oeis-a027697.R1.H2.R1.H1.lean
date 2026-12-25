import OMAReductions.R_oeis_a027697_R1_H2_R1

-- Step oeis-a027697.R1.H2.R1.H1: finite window x <= 300: each case is decided by the kernel (primality, binary weight and both counts).

theorem OMA.solution : OMA.R_oeis_a027697_R1_H2_R1.H1 := by
  intro x hx
  interval_cases x <;> decide +kernel
