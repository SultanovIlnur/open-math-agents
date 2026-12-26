import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1

-- Step: the window is empty. No odd n ≤ 300 is perfect: the kernel checks that the proper
-- divisors of every odd n ≤ 300 do not sum to n, which contradicts the hypothesis Perfect n.

private theorem no_odd_perfect : ∀ n < 301, n % 2 = 1 → ∑ i ∈ Nat.properDivisors n, i ≠ n := by
  decide +kernel

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1.H1 := by
  intro n q k m hn hodd hp _ _ _ _ _ _
  exact absurd hp.1 (no_odd_perfect n (by omega) (Nat.odd_iff.mp hodd))
