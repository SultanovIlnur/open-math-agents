import OMAReductions.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a087713.R1.H1.R1.H1.R1.H1.R1.H1: finite check over primes p <= 300. For each p a witness
-- prime r at least every prime divisor q >= 5 of p + 1 (decide over the divisors of p + 1), with
-- s = 2r - 1 or 2r + 1 prime and s <= p.

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p q hp' hp hq h5 hd
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 3, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · have key : ∀ x ∈ Nat.divisors 4, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 6, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 8, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 12, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 14, x.Prime → 5 ≤ x → x ≤ 7 := by decide
    exact ⟨7, 13, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 18, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 20, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 24, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 30, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 32, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 38, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 42, x.Prime → 5 ≤ x → x ≤ 7 := by decide
    exact ⟨7, 13, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 44, x.Prime → 5 ≤ x → x ≤ 11 := by decide
    exact ⟨11, 23, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 48, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 54, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 60, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 62, x.Prime → 5 ≤ x → x ≤ 31 := by decide
    exact ⟨31, 61, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 68, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 72, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 74, x.Prime → 5 ≤ x → x ≤ 37 := by decide
    exact ⟨37, 73, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 80, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 84, x.Prime → 5 ≤ x → x ≤ 7 := by decide
    exact ⟨7, 13, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 90, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 98, x.Prime → 5 ≤ x → x ≤ 7 := by decide
    exact ⟨7, 13, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 102, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 104, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 108, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 110, x.Prime → 5 ≤ x → x ≤ 11 := by decide
    exact ⟨11, 23, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 114, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 128, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 132, x.Prime → 5 ≤ x → x ≤ 11 := by decide
    exact ⟨11, 23, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 138, x.Prime → 5 ≤ x → x ≤ 23 := by decide
    exact ⟨23, 47, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 140, x.Prime → 5 ≤ x → x ≤ 7 := by decide
    exact ⟨7, 13, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 150, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 152, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 158, x.Prime → 5 ≤ x → x ≤ 79 := by decide
    exact ⟨79, 157, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 164, x.Prime → 5 ≤ x → x ≤ 41 := by decide
    exact ⟨41, 83, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 168, x.Prime → 5 ≤ x → x ≤ 7 := by decide
    exact ⟨7, 13, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 174, x.Prime → 5 ≤ x → x ≤ 29 := by decide
    exact ⟨29, 59, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 180, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 182, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 192, x.Prime → 5 ≤ x → False := by decide
    exact (key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5).elim
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 194, x.Prime → 5 ≤ x → x ≤ 97 := by decide
    exact ⟨97, 193, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 198, x.Prime → 5 ≤ x → x ≤ 11 := by decide
    exact ⟨11, 23, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 200, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 212, x.Prime → 5 ≤ x → x ≤ 53 := by decide
    exact ⟨53, 107, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 224, x.Prime → 5 ≤ x → x ≤ 7 := by decide
    exact ⟨7, 13, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 228, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 230, x.Prime → 5 ≤ x → x ≤ 23 := by decide
    exact ⟨23, 47, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 234, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 240, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 242, x.Prime → 5 ≤ x → x ≤ 11 := by decide
    exact ⟨11, 23, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 252, x.Prime → 5 ≤ x → x ≤ 7 := by decide
    exact ⟨7, 13, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 258, x.Prime → 5 ≤ x → x ≤ 53 := by decide
    exact ⟨53, 107, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 264, x.Prime → 5 ≤ x → x ≤ 11 := by decide
    exact ⟨11, 23, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 270, x.Prime → 5 ≤ x → x ≤ 5 := by decide
    exact ⟨5, 11, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 272, x.Prime → 5 ≤ x → x ≤ 19 := by decide
    exact ⟨19, 37, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 278, x.Prime → 5 ≤ x → x ≤ 139 := by decide
    exact ⟨139, 277, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 282, x.Prime → 5 ≤ x → x ≤ 53 := by decide
    exact ⟨53, 107, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 284, x.Prime → 5 ≤ x → x ≤ 79 := by decide
    exact ⟨79, 157, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · have key : ∀ x ∈ Nat.divisors 294, x.Prime → 5 ≤ x → x ≤ 7 := by decide
    exact ⟨7, 13, by norm_num, key q (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) hq h5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
