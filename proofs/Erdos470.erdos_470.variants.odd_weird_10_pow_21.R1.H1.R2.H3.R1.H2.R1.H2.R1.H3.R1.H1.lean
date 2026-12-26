import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1_H3_R1

-- Step: the window n ≤ 300 is empty. The sorted prime factors of n are 3, 7, p, q, r, s, t, so their
-- product, at least 3 * 7 * 2 ^ 5 = 672, divides n; n is odd, hence positive, so n ≥ 672.

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n p q r s t hn _ hodd _ _ hsort _ _ _ _
  exfalso
  have hn0 : 0 < n := hodd.pos
  have hmem : ∀ x ∈ [3, 7, p, q, r, s, t], 2 ≤ x := by
    intro x hx
    rw [← hsort, Finset.mem_sort] at hx
    exact (Nat.prime_of_mem_primeFactors hx).two_le
  have hP : ∏ x ∈ n.primeFactors, x = 3 * (7 * (p * (q * (r * (s * t))))) := by
    have h := List.prod_toFinset (fun x : ℕ => x) (Finset.sort_nodup n.primeFactors (· ≤ ·))
    rw [Finset.sort_toFinset, hsort] at h
    rw [h]
    simp
  have hdvd := Nat.prod_primeFactors_dvd n
  rw [hP] at hdvd
  have hle := Nat.le_of_dvd hn0 hdvd
  have hp2 := hmem p (by simp)
  have hq2 := hmem q (by simp)
  have hr2 := hmem r (by simp)
  have hs2 := hmem s (by simp)
  have ht2 := hmem t (by simp)
  have h32 : 2 * (2 * (2 * (2 * 2))) ≤ p * (q * (r * (s * t))) :=
    Nat.mul_le_mul hp2 (Nat.mul_le_mul hq2 (Nat.mul_le_mul hr2 (Nat.mul_le_mul hs2 ht2)))
  generalize p * (q * (r * (s * t))) = X at hle h32
  omega
