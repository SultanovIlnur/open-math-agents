import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R1

-- Step mse-3683851.R1.H1.R1.H2.R1.H1: for each n in (126, 300], n <= k^2 forces k >= ceil(sqrt n), and the next prime p >= n satisfies p - n < ceil(sqrt n) (explicit p per case).

theorem OMA.solution : OMA.R_mse_3683851_R1_H1_R1_H2_R1.H1 := by
  intro n k hn h1 h2
  interval_cases n
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨127, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨131, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨131, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨131, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨131, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨137, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨137, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨137, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨137, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨137, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨137, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨139, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨139, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 12 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨149, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨151, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨151, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨157, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨157, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨157, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨157, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨157, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨157, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨163, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨163, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨163, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨163, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨163, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨163, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨167, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨167, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨167, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨167, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨173, by norm_num, by norm_num, by omega⟩
  · have hs : 13 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 12 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨173, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨173, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨173, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨173, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨173, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨179, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨179, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨179, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨179, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨179, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨179, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨181, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨181, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨191, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨193, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨193, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨197, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨197, by norm_num, by norm_num, by omega⟩
  · have hs : 14 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨197, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨197, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨199, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨199, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨211, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨223, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨227, by norm_num, by norm_num, by omega⟩
  · have hs : 15 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 14 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨227, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨227, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨227, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨229, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨229, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨233, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨233, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨233, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨233, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨239, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨239, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨239, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨239, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨239, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨239, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨241, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨241, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨251, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨257, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨257, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨257, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨257, by norm_num, by norm_num, by omega⟩
  · have hs : 16 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨257, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨257, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨263, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨263, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨263, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨263, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨263, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨263, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨269, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨269, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨269, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨269, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨269, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨269, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨271, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨271, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨277, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨277, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨277, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨277, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨277, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨277, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨281, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨281, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨281, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨281, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨283, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨283, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 17 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨293, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨307, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨307, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨307, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨307, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨307, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨307, by norm_num, by norm_num, by omega⟩
  · have hs : 18 ≤ k := by
      by_contra h
      have h' : k ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h'
      omega
    exact ⟨307, by norm_num, by norm_num, by omega⟩
