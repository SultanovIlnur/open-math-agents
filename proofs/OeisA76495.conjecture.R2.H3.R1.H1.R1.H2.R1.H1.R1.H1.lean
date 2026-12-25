import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1

-- Step OeisA76495.conjecture.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1: vacuous: 5^(factorization of m at 5) divides m, and 5^12 = 244140625 > 300.

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m hm hodd
  intros
  exfalso
  have hpos : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact absurd hodd (by decide))
  have hle := Nat.le_of_dvd hpos (Nat.ordProj_dvd m 5)
  have hp : 5 ^ 12 ≤ 5 ^ (m.factorization 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hv : (5 : ℕ) ^ 12 = 244140625 := by norm_num
  rw [hv] at hp
  omega
