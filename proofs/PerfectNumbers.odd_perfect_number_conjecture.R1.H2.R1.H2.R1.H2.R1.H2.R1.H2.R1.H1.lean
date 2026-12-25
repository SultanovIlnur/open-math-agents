import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: vacuous. An odd n has all prime factors at least 3, so 3^(#prime factors) <= n <= 300 < 3^7.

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

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hp hodd hc _
  exfalso
  have h3 := three_pow_card_le n hp.2 hodd
  have h7 : 3 ^ 7 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hc
  norm_num at h7
  omega
