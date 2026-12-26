import OMAReductions.R_oeis_a186253_R1_H1_R1_H2_R1

-- Step oeis-a186253.R1.H1.R1.H2.R1.H1: vacuous. For i <= 300, 0 < v i and 1 < gcd (v i) (i + 1) hold
-- only at i = 49, 51, 80, 158 (kernel check), where v (i + 1) = 40, 26, 75, 153 and
-- i + 2 + v (i + 1) = 91, 79, 157, 313. Its only divisor d with 9 <= d < v (i + 1) is 13 (for 91),
-- which is prime.

open OMA.S_oeis_a186253 (v)

set_option maxRecDepth 100000 in
private theorem key : ∀ i < 301, (0 < v i ∧ 1 < Nat.gcd (v i) (i + 1)) →
    i = 49 ∨ i = 51 ∨ i = 80 ∨ i = 158 := by
  decide +kernel

private theorem v50 : v (49 + 1) = 40 := by decide +kernel
private theorem v52 : v (51 + 1) = 26 := by decide +kernel
private theorem v81 : v (80 + 1) = 75 := by decide +kernel
private theorem v159 : v (158 + 1) = 153 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a186253_R1_H1_R1_H2_R1.H1 := by
  intro i d hi h0 hg h9 hnp hodd hN hgd hlt hmf hdvd hx
  exfalso
  rcases key i (by omega) ⟨h0, hg⟩ with rfl | rfl | rfl | rfl
  · rw [v50] at hlt hdvd
    interval_cases d <;> first | omega | exact absurd (by norm_num) hnp
  · rw [v52] at hlt hdvd
    interval_cases d <;> omega
  · rw [v81] at hlt hdvd
    interval_cases d <;> omega
  · rw [v159] at hlt hdvd
    interval_cases d <;> omega
