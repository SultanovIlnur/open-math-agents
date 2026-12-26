import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1

-- Step: the window is empty. Already 3 of the congruence conditions leave no n with
-- 71 ≤ n ≤ 371; the kernel checks every n below 372 against them (lists copied verbatim from H1).

namespace OMA.A336344W1

def L0 : List ℕ := [0, 15, 24]

def L1 : List ℕ := [9, 16, 18, 21, 23, 35, 40, 45, 47, 56, 62, 81, 97, 101, 117, 123, 142, 156, 157, 161, 165, 172, 192, 193, 208, 234, 245, 249, 250, 251, 265, 269, 275, 279, 294, 310, 320, 329, 333, 348]

set_option synthInstance.maxSize 4096 in
theorem key : ∀ n : ℕ, n < 372 → 71 ≤ n → n ≤ 371 → n % 32 = 6 → n % 27 ∈ L0 → n % 361 ∉ L1 → False := by
  decide +kernel

end OMA.A336344W1

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact (OMA.A336344W1.key n (by omega) h0 h1 h2 h3 h14).elim
