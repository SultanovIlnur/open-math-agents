import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2: write a = 4 r - 1 and s = sqrt (a ^ 2 + 256 q) = a + d. Then d (2 a + d) = 256 q.
-- From s ≡ a ≡ 3 (mod 4), d ≡ 0 (mod 4) and 2 a + d = 2 o with o odd, so d o = 128 q forces
-- 128 ∣ d. With d = 128 j (j ≥ 1), o = a + 64 j and q = j (4 r - 1 + 64 j); take k = j - 1.

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r q hr hq hsqr hmod
  obtain ⟨s, hs⟩ := hsqr
  have hsq : Nat.sqrt ((4 * r - 1) ^ 2 + 256 * q) = s := by
    rw [hs]
    exact Nat.sqrt_eq s
  rw [hsq] at hmod
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * r - 1 := ⟨_, rfl⟩
  rw [← ha] at hs
  have ha3 : a % 4 = 3 := by omega
  have hgt : a < s := by
    by_contra hc
    have h1 : s * s ≤ a * a := Nat.mul_self_le_mul_self (not_lt.mp hc)
    nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, s = a + d := ⟨s - a, by omega⟩
  have hd : d * (2 * a + d) = 256 * q := by nlinarith [hs]
  have hd4 : d % 4 = 0 := by omega
  obtain ⟨o, ho⟩ : ∃ o, 2 * a + d = 2 * o := ⟨a + d / 2, by omega⟩
  have hoodd : o % 2 = 1 := by omega
  have h128 : d * o = 128 * q := by
    rw [ho] at hd
    nlinarith [hd]
  have h2 : Nat.Coprime 2 o := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop : Nat.Coprime 128 o := by
    have := Nat.Coprime.pow_left 7 h2
    norm_num at this
    exact this
  have h128d : 128 ∣ d := hcop.dvd_of_dvd_mul_right ⟨q, h128⟩
  obtain ⟨j, rfl⟩ := h128d
  have hj : 1 ≤ j := by omega
  have hoj : o = a + 64 * j := by omega
  have hq' : j * o = q := by nlinarith [h128]
  refine ⟨j - 1, ?_⟩
  rw [← hq', hoj, ha]
  have e1 : j - 1 + 1 = j := by omega
  have e2 : 4 * r + 64 * (j - 1) + 63 = 4 * r - 1 + 64 * j := by omega
  rw [e1, e2]
