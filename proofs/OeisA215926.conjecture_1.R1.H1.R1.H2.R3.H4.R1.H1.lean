import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H4_R1

-- Step OeisA215926.conjecture_1.R1.H1.R1.H2.R3.H4.R1.H1: vacuous: an odd b > 0 has 3^(number of prime factors) <= b, and 3^6 = 729 > 300, so b <= 300 has at most 5 prime factors.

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

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H4_R1.H1 := by
  intro b hb hodd h1 hc
  have h3 := three_pow_card_le b (by omega) hodd
  have h6 : 3 ^ 6 ≤ 3 ^ b.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h729 : (3 : ℕ) ^ 6 = 729 := by norm_num
  rw [h729] at h6
  omega
