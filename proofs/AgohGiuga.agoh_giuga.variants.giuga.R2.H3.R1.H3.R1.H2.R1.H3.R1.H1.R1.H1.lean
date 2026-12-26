import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H1: vacuous window: n.primeFactors.card <= n + 1 <= 301 < 10 ^ 55000, against the hypothesis 10 ^ 55000 <= n.primeFactors.card.

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n hn
  intros
  exfalso
  have hsub : n.primeFactors ⊆ Finset.range (n + 1) := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hb : (301 : ℕ) < 10 ^ 55000 :=
    lt_of_lt_of_le (by norm_num : (301 : ℕ) < 10 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  omega
