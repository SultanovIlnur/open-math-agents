import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @bigdegenenergy

-- Step: two checker lemmas. Chunking: index i < n sits at offset i % B of chunk i / B, and that
-- chunk index is below (n + B - 1) / B. Primality: a composite p >= 2 has its least factor d with
-- 2 <= d and d * d <= p, so d <= sqrt p and p % d = 0, which the check excludes.

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  refine ⟨fun n B f hB h => ?_, fun p hp => ?_⟩
  · rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    have h1 : i / B * B ≤ i := Nat.div_mul_le_self i B
    have h2 : i / B * B + i % B = i := Nat.div_add_mod' i B
    have hc : i / B < (n + B - 1) / B := by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hB, Nat.add_mul, one_mul]
      omega
    have hr := List.all_eq_true.1 (h (i / B) hc) (i % B) (List.mem_range.2 (Nat.mod_lt i hB))
    rw [h2, Bool.or_eq_true, decide_eq_true_iff] at hr
    rcases hr with hr | hr
    · omega
    · exact hr
  · rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at hp
    obtain ⟨h2, hall⟩ := hp
    by_contra hnp
    have hmf := Nat.minFac_prime (show p ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    rw [pow_two] at hsq
    have hd := hall p.minFac (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_sqrt.2 hsq)))
    rw [decide_eq_true_iff] at hd
    rcases hd with hd | hd
    · exact absurd hmf.two_le (by omega)
    · exact hd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

