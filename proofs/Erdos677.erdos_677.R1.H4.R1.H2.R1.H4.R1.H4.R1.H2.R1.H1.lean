import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1: vacuous window: k <= 300 contradicts the lower bound 16416 on (a multiple of) k.

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro k m n h0
  intros
  exfalso
  have hb : (300 : ℕ) < 16416 := by decide +kernel
  omega
