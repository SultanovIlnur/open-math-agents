import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H2_R1

-- Step OeisA76495.conjecture.R2.H4.R1.H2.R3.H3.R1.H2.R1.H1: vacuous window: s.primeFactors.card <= s + 1 <= 301 < 1967, against the hypothesis 1967 <= s.primeFactors.card.

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro s hs h
  exfalso
  obtain ⟨_, _, h1967, _, _⟩ := h
  have hsub : s.primeFactors ⊆ Finset.range (s + 1) := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  omega
