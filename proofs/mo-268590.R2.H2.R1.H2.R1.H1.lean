import OMAReductions.R_mo_268590_R2_H2_R1_H2_R1

-- Step mo-268590.R2.H2.R1.H2.R1.H1: finite check. N <= 300 < 2^9 <= b^9 gives at most 9 digits in base b, so
-- b < 3 * (9 - 1) = 24; the kernel checks every N <= 300 and 2 <= b < 24 and finds no N that is a
-- nontrivial palindrome in all four bases b, b+1, b+2, b+3.

open OMA.S_mo_268590

set_option maxRecDepth 100000 in
private theorem key : ∀ N < 301, ∀ b < 24, 2 ≤ b → ¬ (∀ i < 4, 2 ≤ (Nat.digits (b + i) N).length ∧
    (Nat.digits (b + i) N).reverse = Nat.digits (b + i) N) := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_268590_R2_H2_R1_H2_R1.H1 := by
  intro N b hN hb _ hlt _ _ hall
  have h512 : N < 2 ^ 9 := by
    have : (2 : ℕ) ^ 9 = 512 := by norm_num
    omega
  have hlen : (Nat.digits b N).length ≤ 9 :=
    (Nat.digits_length_le_iff (by omega) N).mpr (lt_of_lt_of_le h512 (Nat.pow_le_pow_left hb 9))
  exact key N (by omega) b (by omega) hb hall
