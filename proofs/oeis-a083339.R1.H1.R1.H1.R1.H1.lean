import OMAReductions.R_oeis_a083339_R1_H1_R1_H1_R1

-- Step oeis-a083339.R1.H1.R1.H1.R1.H1: n = p c with c >= 2, so n - p is a multiple of 4 that is at least 4 and at most 300, hence a sum of two primes (explicit Goldbach pairs up to 300).

private theorem gold : ∀ m : ℕ, m ≤ 300 → m % 4 = 0 → 4 ≤ m →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  intro m hm h4 h
  interval_cases m
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 41, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 103, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 127, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 151, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 157, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 157, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 163, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 167, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 173, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 173, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 181, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 181, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨11, 181, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 193, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 197, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 199, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨11, 197, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨13, 199, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 211, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨23, 197, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨13, 211, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 223, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 229, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 233, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 233, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 241, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 241, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨11, 241, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 251, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 257, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 257, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 263, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 269, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 271, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 277, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 281, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 283, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨11, 281, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 293, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 293, by norm_num, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a083339_R1_H1_R1_H1_R1.H1 := by
  intro n p hn hp hodd hd hlt hmod
  obtain ⟨c, rfl⟩ := hd
  have h2 := hp.two_le
  have hc : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c <;> simp at hlt
    · exact h
  have h2p : 2 * p ≤ p * c := by nlinarith
  obtain ⟨q, r, hq, hr, hqr⟩ := gold (p * c - p) (by omega) (by omega) (by omega)
  exact ⟨q, r, hq, hr, by omega⟩
