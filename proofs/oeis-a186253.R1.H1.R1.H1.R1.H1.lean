import OMAReductions.R_oeis_a186253_R1_H1_R1_H1_R1

-- Step oeis-a186253.R1.H1.R1.H1.R1.H1: vacuous. For i <= 300, 0 < v i and 1 < gcd (v i) (i + 1) hold
-- only at i = 49, 51, 80, 158 (kernel check), where v (i + 1) = 40, 26, 75, 153 and
-- i + 2 + v (i + 1) = 91, 79, 157, 313. No d with v (i + 1) / 2 < d < v (i + 1) divides it.

open OMA.S_oeis_a186253 (v)

set_option maxRecDepth 100000 in
private theorem key : ∀ i < 301, (0 < v i ∧ 1 < Nat.gcd (v i) (i + 1)) →
    i = 49 ∨ i = 51 ∨ i = 80 ∨ i = 158 := by
  decide +kernel

private theorem v50 : v (49 + 1) = 40 := by decide +kernel
private theorem v52 : v (51 + 1) = 26 := by decide +kernel
private theorem v81 : v (80 + 1) = 75 := by decide +kernel
private theorem v159 : v (158 + 1) = 153 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a186253_R1_H1_R1_H1_R1.H1 := by
  intro i d hi h0 hg hd hodd hN hgd hlt h2 hdvd hx
  exfalso
  rcases key i (by omega) ⟨h0, hg⟩ with rfl | rfl | rfl | rfl
  · rw [v50] at hlt h2 hdvd
    have : 20 < d := by omega
    interval_cases d <;> omega
  · rw [v52] at hlt h2 hdvd
    have : 13 < d := by omega
    interval_cases d <;> omega
  · rw [v81] at hlt h2 hdvd
    have : 37 < d := by omega
    interval_cases d <;> omega
  · rw [v159] at hlt h2 hdvd
    have : 76 < d := by omega
    interval_cases d <;> omega
