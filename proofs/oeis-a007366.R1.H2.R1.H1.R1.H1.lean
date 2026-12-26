import OMAReductions.R_oeis_a007366_R1_H2_R1_H1_R1

-- Step oeis-a007366.R1.H2.R1.H1.R1.H1: vacuous: 2209 = 47^2 divides x, so phi(2209) = 2162 divides phi(x) > 0, hence phi(x) >= 2162 > 300 >= k and x is not in the set {m | phi m = k}.

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H1_R1.H1 := by
  intro k x hk hx _ _ _ _ _ _ h47 heq
  have hd := Nat.totient_dvd_of_dvd h47
  have hphi : Nat.totient 2209 = 2162 := by
    rw [show (2209 : ℕ) = 47 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]
    norm_num
  have hmem : x ∈ ({x, 3 * (x / 2)} : Set ℕ) := Set.mem_insert x _
  rw [← heq] at hmem
  have hxk : Nat.totient x = k := hmem
  have hpos : 0 < Nat.totient x := Nat.totient_pos.mpr hx
  rw [hphi] at hd
  have := Nat.le_of_dvd hpos hd
  omega
