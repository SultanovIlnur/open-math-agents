import OMAReductions.R_oeis_a007850_R1_H3_R1_H2_R1

-- Step oeis-a007850.R1.H3.R1.H2.R1.H1: vacuous: n has at most n + 1 <= 301 prime factors, fewer than 30678.

theorem OMA.solution : OMA.R_oeis_a007850_R1_H3_R1_H2_R1.H1 := by
  intro n hn _ _ _ hc _
  exfalso
  have h := Finset.card_le_card (show n.primeFactors ⊆ Finset.range (n + 1) from
    fun p hp => Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp)))
  rw [Finset.card_range] at h
  omega
