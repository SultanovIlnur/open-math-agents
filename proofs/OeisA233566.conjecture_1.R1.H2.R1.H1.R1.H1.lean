import OMAReductions.R_OeisA233566_conjecture_1_R1_H2_R1_H1_R1

-- Step OeisA233566.conjecture_1.R1.H2.R1.H1.R1.H1: for each even n in (10000, 11000]
-- explicit primes p and m > 3 with n = p + m and p (m - 1) - 1 prime (found by a computer search); φ m = m - 1.

theorem OMA.solution : OMA.R_OeisA233566_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2 h3 _ _
  interval_cases n
  · exact absurd h3 (by decide)
  · exact ⟨9929, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9967, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9209, 797, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9857, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9973, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9743, 269, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10007, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9619, 397, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10007, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9623, 397, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9859, 163, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9371, 653, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨8429, 1597, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10009, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9941, 89, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9923, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9973, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9929, 107, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9887, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9811, 229, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9929, 113, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9851, 193, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10009, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9587, 461, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10007, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9871, 181, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10037, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9929, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10039, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10007, 53, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9923, 139, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9967, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9929, 137, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9689, 379, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9733, 337, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10061, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9767, 307, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10069, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10067, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9803, 277, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9421, 661, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10067, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9929, 157, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9949, 139, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10037, 53, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9931, 163, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9973, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9833, 271, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10009, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10037, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10103, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10069, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9437, 677, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9749, 367, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10009, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 41, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9791, 331, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9547, 577, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9929, 199, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10111, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10061, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10103, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10099, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10133, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9929, 211, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10099, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10103, 41, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9769, 379, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9689, 461, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10111, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9539, 617, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9719, 439, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10141, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10091, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10067, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10159, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9719, 449, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10139, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10111, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10091, 83, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10139, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10069, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10151, 29, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9871, 313, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10039, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9689, 503, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9857, 337, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10099, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10193, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10141, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10193, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10139, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9157, 1051, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10163, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10193, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9973, 241, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 139, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10177, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10163, 59, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10163, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10159, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10037, 191, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10211, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10159, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10223, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 157, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10177, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10223, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10223, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10177, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨8969, 1277, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 79, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9967, 283, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10223, 29, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10223, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10159, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10253, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10247, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10069, 193, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10193, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10069, 199, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10211, 59, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10253, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10243, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 107, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10247, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10273, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10253, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9679, 607, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 29, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10223, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10273, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10271, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9749, 547, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9439, 859, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 41, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10271, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9883, 421, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10301, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 229, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10273, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10271, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9739, 577, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10247, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10159, 163, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10301, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨8999, 1327, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9049, 1279, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10301, 29, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10177, 157, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9839, 499, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10243, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10301, 41, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10271, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10009, 337, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9839, 509, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10343, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10333, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10337, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 277, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9949, 409, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10331, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10357, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 107, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10037, 331, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10273, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10343, 29, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10337, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10369, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9887, 491, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10313, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10369, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10343, 41, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10039, 349, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10343, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10253, 139, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10333, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 137, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10333, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10331, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10343, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9829, 577, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10337, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10343, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10303, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10391, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10399, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10313, 107, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10223, 199, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10273, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 167, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9677, 751, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9967, 463, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10331, 101, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10253, 181, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9949, 487, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 149, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10433, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10399, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10253, 191, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 157, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10429, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10427, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10433, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10357, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9629, 827, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10247, 211, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10333, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10391, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10433, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10459, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10463, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10271, 199, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10459, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10457, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10139, 337, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10459, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10463, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10463, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10477, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨8849, 1637, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10079, 409, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10453, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10487, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10487, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9949, 547, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10487, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10391, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10303, 199, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10457, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 337, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10369, 139, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10463, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 223, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10501, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9419, 1097, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10337, 181, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10501, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10061, 463, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10459, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10247, 281, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10457, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10453, 79, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10487, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10399, 139, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 41, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10463, 79, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10513, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10529, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 379, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10513, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 53, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10487, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10459, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 59, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10459, 103, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10391, 173, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10559, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10459, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10529, 41, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10529, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10243, 331, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10559, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10427, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10429, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 83, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10487, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10429, 157, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10529, 59, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10559, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10531, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10463, 131, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10589, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10459, 139, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 101, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10391, 211, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10531, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10601, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10427, 181, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10597, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10529, 83, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10067, 547, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10039, 577, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10613, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10463, 157, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10513, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10613, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10559, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10009, 619, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10607, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10613, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10627, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10589, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10607, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10333, 307, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 353, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10487, 157, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10099, 547, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10337, 311, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10589, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10429, 223, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10631, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10529, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10627, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10613, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10601, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10597, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9479, 1187, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10559, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10663, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10667, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10601, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10369, 307, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10667, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 181, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9871, 811, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10613, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 397, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10357, 331, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10667, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10589, 103, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10657, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10559, 137, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10667, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10627, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10613, 89, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10691, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10639, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 419, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10667, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9661, 1051, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10601, 113, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 457, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10687, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10709, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10529, 193, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10267, 457, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 467, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10667, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10687, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10601, 131, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10607, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10729, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10589, 149, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10457, 283, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10729, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10691, 53, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10399, 349, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10667, 83, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10253, 499, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10627, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10687, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10709, 53, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10691, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10459, 307, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 29, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10729, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10691, 83, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10709, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10627, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10631, 149, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10709, 73, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10753, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10589, 199, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10771, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 53, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10613, 181, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10639, 157, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 59, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10781, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10141, 661, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10667, 137, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10799, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10729, 79, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10781, 29, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10799, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10753, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10259, 557, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10607, 211, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10723, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10589, 233, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10301, 523, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10789, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 89, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10601, 229, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10789, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10607, 227, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10559, 277, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10597, 241, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10691, 149, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10781, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10831, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10499, 347, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10837, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10151, 701, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10691, 163, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10729, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10853, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10709, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10723, 139, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10853, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10289, 577, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10789, 79, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10853, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10859, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10723, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10859, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10799, 79, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10861, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10859, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10847, 37, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10789, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10607, 281, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10859, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10711, 181, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10847, 47, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10739, 157, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10789, 109, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10733, 167, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10883, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10723, 181, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9719, 1187, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9857, 1051, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10099, 811, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10889, 23, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10853, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10429, 487, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10667, 251, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10781, 139, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10711, 211, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10853, 71, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10859, 67, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10867, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10889, 41, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10781, 151, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10891, 43, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9029, 1907, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9479, 1459, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10861, 79, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10889, 53, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10847, 97, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10939, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10559, 389, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10889, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10939, 13, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10937, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9209, 1747, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10939, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10853, 107, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10613, 349, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10837, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10169, 797, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10937, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10909, 61, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10883, 89, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10847, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨9859, 1117, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10973, 5, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10973, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10903, 79, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10691, 293, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10859, 127, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10957, 31, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10979, 11, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10331, 661, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10987, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10979, 17, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10979, 19, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
  · exact absurd h3 (by decide)
  · exact ⟨10993, 7, by norm_num, by decide, by norm_num, by norm_num, by rw [Nat.totient_prime (by norm_num)]; norm_num⟩
