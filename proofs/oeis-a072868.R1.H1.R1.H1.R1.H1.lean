import OMAReductions.R_oeis_a072868_R1_H1_R1_H1_R1

-- Step oeis-a072868.R1.H1.R1.H1.R1.H1: for each odd k <= 300, sigma(k) is computed by the kernel, the equation sigma(k) - k = s^2 bounds s, and each remaining s is checked by the kernel.

theorem OMA.solution : OMA.R_oeis_a072868_R1_H1_R1_H1_R1.H1 := by
  intro k s hk h1 hodd hsodd h
  interval_cases k
  · have hv : ArithmeticFunction.sigma 1 1 = 1 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 0 := by
      by_contra hc
      have h2 : 1 ≤ s ^ 2 := by
        calc 1 = 1 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 3 = 4 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 5 = 6 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 7 = 8 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 9 = 13 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 2 := by
      by_contra hc
      have h2 : 9 ≤ s ^ 2 := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 11 = 12 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 13 = 14 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 15 = 24 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 3 := by
      by_contra hc
      have h2 : 16 ≤ s ^ 2 := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 17 = 18 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 19 = 20 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 21 = 32 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 3 := by
      by_contra hc
      have h2 : 16 ≤ s ^ 2 := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 23 = 24 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 25 = 31 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 2 := by
      by_contra hc
      have h2 : 9 ≤ s ^ 2 := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 27 = 40 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 3 := by
      by_contra hc
      have h2 : 16 ≤ s ^ 2 := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 29 = 30 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 31 = 32 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 33 = 48 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 3 := by
      by_contra hc
      have h2 : 16 ≤ s ^ 2 := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 35 = 48 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 3 := by
      by_contra hc
      have h2 : 16 ≤ s ^ 2 := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 37 = 38 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 39 = 56 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 4 := by
      by_contra hc
      have h2 : 25 ≤ s ^ 2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 41 = 42 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 43 = 44 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 45 = 78 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 47 = 48 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 49 = 57 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 2 := by
      by_contra hc
      have h2 : 9 ≤ s ^ 2 := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 51 = 72 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 4 := by
      by_contra hc
      have h2 : 25 ≤ s ^ 2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 53 = 54 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 55 = 72 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 4 := by
      by_contra hc
      have h2 : 25 ≤ s ^ 2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 57 = 80 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 4 := by
      by_contra hc
      have h2 : 25 ≤ s ^ 2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 59 = 60 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 61 = 62 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 63 = 104 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 65 = 84 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 4 := by
      by_contra hc
      have h2 : 25 ≤ s ^ 2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 67 = 68 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 69 = 96 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 71 = 72 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 73 = 74 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 75 = 124 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 7 := by
      by_contra hc
      have h2 : 64 ≤ s ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 77 = 96 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 4 := by
      by_contra hc
      have h2 : 25 ≤ s ^ 2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 79 = 80 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 81 = 121 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 83 = 84 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 85 = 108 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 4 := by
      by_contra hc
      have h2 : 25 ≤ s ^ 2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 87 = 120 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 89 = 90 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 91 = 112 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 4 := by
      by_contra hc
      have h2 : 25 ≤ s ^ 2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 93 = 128 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 95 = 120 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 97 = 98 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 99 = 156 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 7 := by
      by_contra hc
      have h2 : 64 ≤ s ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 101 = 102 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 103 = 104 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 105 = 192 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 9 := by
      by_contra hc
      have h2 : 100 ≤ s ^ 2 := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 107 = 108 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 109 = 110 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 111 = 152 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 113 = 114 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 115 = 144 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 117 = 182 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 8 := by
      by_contra hc
      have h2 : 81 ≤ s ^ 2 := by
        calc 81 = 9 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 119 = 144 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 121 = 133 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 3 := by
      by_contra hc
      have h2 : 16 ≤ s ^ 2 := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 123 = 168 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 125 = 156 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 127 = 128 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 129 = 176 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 131 = 132 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 133 = 160 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 135 = 240 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 10 := by
      by_contra hc
      have h2 : 121 ≤ s ^ 2 := by
        calc 121 = 11 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 137 = 138 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 139 = 140 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 141 = 192 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 7 := by
      by_contra hc
      have h2 : 64 ≤ s ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 143 = 168 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 145 = 180 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 147 = 228 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 9 := by
      by_contra hc
      have h2 : 100 ≤ s ^ 2 := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 149 = 150 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 151 = 152 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 153 = 234 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 9 := by
      by_contra hc
      have h2 : 100 ≤ s ^ 2 := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 155 = 192 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 157 = 158 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 159 = 216 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 7 := by
      by_contra hc
      have h2 : 64 ≤ s ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 161 = 192 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 163 = 164 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 165 = 288 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 11 := by
      by_contra hc
      have h2 : 144 ≤ s ^ 2 := by
        calc 144 = 12 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 167 = 168 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 169 = 183 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 3 := by
      by_contra hc
      have h2 : 16 ≤ s ^ 2 := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 171 = 260 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 9 := by
      by_contra hc
      have h2 : 100 ≤ s ^ 2 := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 173 = 174 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 175 = 248 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 8 := by
      by_contra hc
      have h2 : 81 ≤ s ^ 2 := by
        calc 81 = 9 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 177 = 240 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 7 := by
      by_contra hc
      have h2 : 64 ≤ s ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 179 = 180 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 181 = 182 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 183 = 248 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 8 := by
      by_contra hc
      have h2 : 81 ≤ s ^ 2 := by
        calc 81 = 9 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 185 = 228 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 187 = 216 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 189 = 320 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 11 := by
      by_contra hc
      have h2 : 144 ≤ s ^ 2 := by
        calc 144 = 12 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 191 = 192 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 193 = 194 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 195 = 336 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 11 := by
      by_contra hc
      have h2 : 144 ≤ s ^ 2 := by
        calc 144 = 12 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 197 = 198 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 199 = 200 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 201 = 272 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 8 := by
      by_contra hc
      have h2 : 81 ≤ s ^ 2 := by
        calc 81 = 9 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 203 = 240 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 205 = 252 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 207 = 312 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 10 := by
      by_contra hc
      have h2 : 121 ≤ s ^ 2 := by
        calc 121 = 11 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 209 = 240 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 211 = 212 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 213 = 288 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 8 := by
      by_contra hc
      have h2 : 81 ≤ s ^ 2 := by
        calc 81 = 9 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 215 = 264 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 7 := by
      by_contra hc
      have h2 : 64 ≤ s ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 217 = 256 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 219 = 296 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 8 := by
      by_contra hc
      have h2 : 81 ≤ s ^ 2 := by
        calc 81 = 9 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 221 = 252 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 223 = 224 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 225 = 403 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 13 := by
      by_contra hc
      have h2 : 196 ≤ s ^ 2 := by
        calc 196 = 14 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 227 = 228 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 229 = 230 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 231 = 384 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 12 := by
      by_contra hc
      have h2 : 169 ≤ s ^ 2 := by
        calc 169 = 13 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 233 = 234 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 235 = 288 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 7 := by
      by_contra hc
      have h2 : 64 ≤ s ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 237 = 320 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 9 := by
      by_contra hc
      have h2 : 100 ≤ s ^ 2 := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 239 = 240 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 241 = 242 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 243 = 364 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 11 := by
      by_contra hc
      have h2 : 144 ≤ s ^ 2 := by
        calc 144 = 12 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 245 = 342 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 9 := by
      by_contra hc
      have h2 : 100 ≤ s ^ 2 := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 247 = 280 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 249 = 336 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 9 := by
      by_contra hc
      have h2 : 100 ≤ s ^ 2 := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 251 = 252 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 253 = 288 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 5 := by
      by_contra hc
      have h2 : 36 ≤ s ^ 2 := by
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 255 = 432 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 13 := by
      by_contra hc
      have h2 : 196 ≤ s ^ 2 := by
        calc 196 = 14 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 257 = 258 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 259 = 304 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 261 = 390 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 11 := by
      by_contra hc
      have h2 : 144 ≤ s ^ 2 := by
        calc 144 = 12 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 263 = 264 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 265 = 324 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 7 := by
      by_contra hc
      have h2 : 64 ≤ s ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 267 = 360 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 9 := by
      by_contra hc
      have h2 : 100 ≤ s ^ 2 := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 269 = 270 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 271 = 272 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 273 = 448 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 13 := by
      by_contra hc
      have h2 : 196 ≤ s ^ 2 := by
        calc 196 = 14 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 275 = 372 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 9 := by
      by_contra hc
      have h2 : 100 ≤ s ^ 2 := by
        calc 100 = 10 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 277 = 278 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 279 = 416 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 11 := by
      by_contra hc
      have h2 : 144 ≤ s ^ 2 := by
        calc 144 = 12 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 281 = 282 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 283 = 284 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 285 = 480 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 13 := by
      by_contra hc
      have h2 : 196 ≤ s ^ 2 := by
        calc 196 = 14 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 287 = 336 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 7 := by
      by_contra hc
      have h2 : 64 ≤ s ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 289 = 307 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 4 := by
      by_contra hc
      have h2 : 25 ≤ s ^ 2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 291 = 392 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 10 := by
      by_contra hc
      have h2 : 121 ≤ s ^ 2 := by
        calc 121 = 11 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 293 = 294 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 1 := by
      by_contra hc
      have h2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 295 = 360 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 8 := by
      by_contra hc
      have h2 : 81 ≤ s ^ 2 := by
        calc 81 = 9 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 297 = 480 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 13 := by
      by_contra hc
      have h2 : 196 ≤ s ^ 2 := by
        calc 196 = 14 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
  · have hv : ArithmeticFunction.sigma 1 299 = 336 := by decide +kernel
    rw [hv] at h
    have hs : s ≤ 6 := by
      by_contra hc
      have h2 : 49 ≤ s ^ 2 := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases s <;> revert h <;> decide +kernel
  · exact absurd hodd (by decide)
