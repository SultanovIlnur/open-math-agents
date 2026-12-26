import OMAReductions.R_oeis_a241492_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a241492.R1.H2.R1.H2.R1.H2.R1.H1: vacuous window: p <= 300 contradicts the lower bound 15750 on (a multiple of) p.

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q s h0
  intros
  exfalso
  have hb : (300 : ℕ) < 15750 := by decide +kernel
  omega
