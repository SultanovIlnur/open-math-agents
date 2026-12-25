import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1

-- Step PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R2.H1.R1.H2.R1.H1: if 61 ∤ t then σ(61 t) = 62 σ(t), and 62 σ(t) = 78 t forces 31 ∣ t, leaving
-- t ∈ {31, 155, 217}, each refuted by multiplicativity; if 61 ∣ t then t = 61 and σ(61^2) = 3783 ≠ 4758.

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro t h1 h2 h3 h4 h
  have hs : ∀ p : ℕ, p.Prime → ArithmeticFunction.sigma 1 p = p + 1 := by
    intro p hp
    rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors]
  obtain ⟨r, rfl⟩ := h2
  by_cases h61 : 61 ∣ 2 * r + 1
  · have ht : 2 * r + 1 = 61 := by omega
    rw [ht, show (61 * 61 : ℕ) = 61 ^ 2 by norm_num,
      ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 61 by norm_num)] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h
  · have hc : Nat.Coprime 61 (2 * r + 1) := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h61
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hs 61 (by norm_num)] at h
    have h31 : 2 * r + 1 = 31 ∨ 2 * r + 1 = 155 ∨ 2 * r + 1 = 217 := by omega
    rcases h31 with h' | h' | h'
    · rw [h', hs 31 (by norm_num)] at h
      omega
    · rw [h', show (155 : ℕ) = 5 * 31 by norm_num,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
        hs 5 (by norm_num), hs 31 (by norm_num)] at h
      omega
    · rw [h', show (217 : ℕ) = 7 * 31 by norm_num,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
        hs 7 (by norm_num), hs 31 (by norm_num)] at h
      omega
