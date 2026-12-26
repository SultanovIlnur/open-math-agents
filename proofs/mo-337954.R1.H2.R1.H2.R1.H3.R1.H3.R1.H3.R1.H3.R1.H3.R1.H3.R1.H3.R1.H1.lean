import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1: the identity
-- 10368 L = 2 (9 (108 t + 1) ^ 3 - 1) + (36 r + 1) ((23328 t + 576) r + 209952 t ^ 2 + 4536 t - 16)
-- gives 36 r + 1 ∣ 10368 L, and 36 r + 1 is coprime to 10368 = 2 ^ 7 3 ^ 4, so it divides L.
-- Also t ≠ 0 (else 36 r + 1 ∣ 8), so L ≥ (9 r + 1) ^ 2 ≥ 36 r + 1 and L / (36 r + 1) > 0.

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro r t hr hd L
  have hL : L = t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) + 2 * r ^ 2 := rfl
  have hX1 : 1 ≤ 9 * (108 * t + 1) ^ 3 := by
    have : 1 ≤ (108 * t + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hP : 16 ≤ (23328 * t + 576) * r + 209952 * t ^ 2 + 4536 * t := by nlinarith
  have hid : 10368 * L = 2 * (9 * (108 * t + 1) ^ 3 - 1) +
      (36 * r + 1) * ((23328 * t + 576) * r + 209952 * t ^ 2 + 4536 * t - 16) := by
    rw [hL]
    zify [hX1, hP]
    ring
  have hdiv : 36 * r + 1 ∣ 10368 * L := by
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hd 2) (dvd_mul_right _ _)
  have hc36 : Nat.Coprime (36 * r + 1) 36 :=
    (Nat.coprime_mul_left_add_left 1 36 r).mpr (Nat.coprime_one_left 36)
  have hcop : Nat.Coprime (36 * r + 1) 10368 :=
    Nat.Coprime.coprime_dvd_right (show 10368 ∣ 36 ^ 4 by norm_num) (hc36.pow_right 4)
  have hML : 36 * r + 1 ∣ L := hcop.dvd_of_dvd_mul_left hdiv
  refine ⟨hML, Nat.div_pos ?_ (by omega)⟩
  have ht : t ≠ 0 := by
    rintro rfl
    have h8 := Nat.le_of_dvd (by norm_num) hd
    norm_num at h8
    omega
  have h1 : (9 * r + 1) ^ 2 ≤ L := by
    rw [hL]
    have : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    nlinarith
  nlinarith
