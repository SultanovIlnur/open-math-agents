import OMAReductions.R_oeis_a064807_R1_H1_R1_H2_R1_H3_R1

-- Step: the single case n = 13. Since 13 is prime its divisors are 1 and 13, so sigma 1 13 = 14,
-- which 13 does not divide.

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a064807_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n _ _ h
  subst h
  rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors (by norm_num : Nat.Prime 13)]
  decide
