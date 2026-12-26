import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Step oeis-a246914.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1: vacuous: for p <= 300, 2p + 1 <= 601 has at most 3 distinct prime factors (3*5*7*11 = 1155), checked by the kernel.

set_option maxRecDepth 100000 in
private theorem few : ∀ p : ℕ, p ≤ 300 → (2 * p + 1).primeFactors.card < 5 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro p k hp
  intros
  exfalso
  have := few p hp
  omega
