import OMAReductions.R_oeis_a339907_R1_H1_R1

-- Step oeis-a339907.R1.H1.R1.H1: vacuous. No odd n <= 300 with at least three prime factors
-- (105, 165, 195, 231, 255, 273, 285) satisfies Korselt's condition p - 1 | n - 1 for all its prime
-- factors (kernel check), so the hypotheses are contradictory.

set_option maxRecDepth 100000 in
private theorem key : ∀ n < 301, n % 2 = 1 → 3 ≤ n.primeFactors.card →
    ∃ p ∈ n.primeFactors, ¬ (p - 1) ∣ (n - 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339907_R1_H1_R1.H1 := by
  intro n k hn hodd _ h3 _ _ hall
  obtain ⟨p, hp, hnd⟩ := key n (by omega) (Nat.odd_iff.mp hodd) h3
  exact absurd (hall p hp) hnd
