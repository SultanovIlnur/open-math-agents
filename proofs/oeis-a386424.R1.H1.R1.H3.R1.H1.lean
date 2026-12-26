import OMAReductions.R_oeis_a386424_R1_H1_R1_H3_R1

-- Step oeis-a386424.R1.H1.R1.H3.R1.H1: vacuous window: w.primeFactors.card <= w + 1 <= 301 < 1173, against the stated lower bound on w.primeFactors.card.

theorem OMA.solution : OMA.R_oeis_a386424_R1_H1_R1_H3_R1.H1 := by
  intro w k h0
  intros
  exfalso
  have hsub : w.primeFactors ⊆ Finset.range (w + 1) := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hb : (301 : ℕ) < 1173 := by norm_num
  omega
