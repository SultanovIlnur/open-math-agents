import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1

-- Step OeisA76495.conjecture.R2.H3.R1.H1.R1.H2.R1.H3.R1.H1: vacuous: an odd w > 0 has 3^(number of prime factors) <= w, so w <= 300 has at most 5 prime factors.

private theorem three_pow_card_le (n : ℕ) (hpos : 0 < n) (hodd : Odd n) :
    3 ^ n.primeFactors.card ≤ n := by
  have h := Finset.pow_card_le_prod n.primeFactors (fun p => p) 3 (fun p hp' => by
    have hpr := Nat.prime_of_mem_primeFactors hp'
    have hd := Nat.dvd_of_mem_primeFactors hp'
    have h2 := hpr.two_le
    rcases hpr.eq_two_or_odd' with h3 | ⟨k, hk⟩
    · subst h3
      have := Nat.odd_iff.mp hodd
      omega
    · show 3 ≤ p
      omega)
  exact h.trans (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n))

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro w hw hodd
  intros
  exfalso
  have hpos : 0 < w := Nat.pos_of_ne_zero (fun h => by subst h; exact absurd hodd (by decide))
  have h3 := three_pow_card_le w hpos hodd
  have h6 : 3 ^ 6 ≤ 3 ^ w.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h729 : (3 : ℕ) ^ 6 = 729 := by norm_num
  rw [h729] at h6
  omega
