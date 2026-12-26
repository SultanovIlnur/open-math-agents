import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2_H2_R1_H2_R1

-- Step HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.H2.R2.H2.R1.H2.R1.H1: vacuous window: m <= 300 contradicts the lower bound 10000 on (a multiple of) m.

theorem OMA.solution : OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro m k p h0
  intros
  exfalso
  have hb : (300 : ℕ) < 10000 := by decide +kernel
  omega
