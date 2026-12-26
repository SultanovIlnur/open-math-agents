import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1

-- Step Grimm.grimm_conjecture_weak.R1.H2.R2.H1.R1.H1: vacuous window: p <= 300 contradicts the lower bound 4111 on (a multiple of) p.

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1.H1 := by
  intro p q h0
  intros
  exfalso
  have hb : (300 : ℕ) < 4111 := by decide +kernel
  omega
