import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1

-- Step: the window is empty. Already 5 of the congruence conditions leave no n with
-- 71 ≤ n ≤ 371; the kernel checks every n below 372 against them (lists copied verbatim from H1).

namespace OMA.A336344W4

def L0 : List ℕ := [4, 11, 17]

def L1 : List ℕ := [4, 12, 16, 20, 25, 38, 41, 42, 56, 69, 76, 79, 80, 87, 94, 97, 103, 107, 110, 120, 141, 145, 147, 148, 160, 162]

def L2 : List ℕ := [8, 13, 16, 20, 21, 25, 32, 33, 36, 47, 58, 67, 73, 75, 81, 93, 100, 104, 105, 106, 117, 127, 137, 149, 158, 159, 168, 174, 179, 190, 194, 236, 247, 278]

set_option synthInstance.maxSize 4096 in
theorem key : ∀ n : ℕ, n < 372 → 71 ≤ n → n ≤ 371 → n % 32 = 30 → n % 3 ≠ 0 → n % 25 ∉ L0 → n % 169 ∉ L1 → n % 289 ∉ L2 → False := by
  decide +kernel

end OMA.A336344W4

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  exact (OMA.A336344W4.key n (by omega) h0 h1 h2 h3 h10 h16 h17).elim
