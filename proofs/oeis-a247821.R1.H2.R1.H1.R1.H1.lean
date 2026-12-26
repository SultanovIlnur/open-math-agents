import OMAReductions.R_oeis_a247821_R1_H2_R1_H1_R1

-- Step oeis-a247821.R1.H2.R1.H1.R1.H1: vacuous. For odd m <= 300, sigma m < 529, so r < 23; the kernel
-- checks every odd 1 < m <= 300 and prime r < 23 with sigma m = r^2, r not dividing m and 3 not
-- dividing r - 1: only m = 3 and m = 81 occur, and both are prime powers.

open ArithmeticFunction

set_option maxRecDepth 100000 in
private theorem sig_lt : ∀ m < 301, m % 2 = 1 → sigma 1 m < 529 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem key : ∀ m < 301, ∀ r < 23, (m % 2 = 1 ∧ 1 < m ∧ r ^ 2 = sigma 1 m ∧ r.Prime ∧
    ¬ r ∣ m ∧ ¬ 3 ∣ r - 1) → m = 3 ∨ m = 81 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a247821_R1_H2_R1_H1_R1.H1 := by
  intro m r hm hodd h1 hpp hr _ hs hrm h3
  exfalso
  have hm2 := Nat.odd_iff.mp hodd
  have hsl := sig_lt m (by omega) hm2
  have hr23 : r < 23 := by
    by_contra h
    have : 23 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  rcases key m (by omega) r hr23 ⟨hm2, h1, hs.symm, hr, hrm, h3⟩ with rfl | rfl
  · exact hpp Nat.prime_three.isPrimePow
  · exact hpp ⟨3, 4, Nat.prime_three.prime, by norm_num, by norm_num⟩
