import OMAReductions.R_mo_336352_R2_H1_R1

-- Step mo-336352.R2.H1.R1.H1: for each n ≤ 300 divisible by 3, either explicit b and a prime p with
-- p ∣ n^2 + b and (4 b - 1) ∣ p + b refute the hypothesis, or explicit b and a composite d with
-- d ∣ n^2 + b and (4 b - 1) ∣ d + b are given (both found by a computer search).

theorem OMA.solution : OMA.R_mo_336352_R2_H1_R1.H1 := by
  intro n h1 h2 h3 h4
  interval_cases n
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 2 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨4, 116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 17 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨2, 649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨4, 146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨5, 3605, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨12, 364, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨3, 7059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 2 4051 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨2, 838, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 41 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 2 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 2 467 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 89 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨3, 22503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 3 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 17 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨3, 32403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 29 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 2 20809 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨3, 723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨2, 23329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 17 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨2, 166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 2 30259 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 3 3319 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 3 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 17 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨7, 371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact absurd (h4 1 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · omega
  · omega
  · exact ⟨2, 45001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
