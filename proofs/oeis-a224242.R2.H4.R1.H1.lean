import OMAReductions.R_oeis_a224242_R2_H4_R1

-- Step oeis-a224242.R2.H4.R1.H1: k = 480 works for every N <= 300: 480^2 xor 481^2 = 31^2 and 480^2 xor 479^2 = 33^2, and 480 = 32 * 15 has no power-of-two part B >= 64.

theorem OMA.solution : OMA.R_oeis_a224242_R2_H4_R1.H1 := by
  intro N hN
  refine ⟨480, by omega, ?_, ?_⟩
  · unfold OMA.S_oeis_a224242.P
    exact ⟨⟨31, by decide +kernel⟩, ⟨33, by decide +kernel⟩⟩
  · rintro B q ⟨s, rfl⟩ hB _ hk
    exfalso
    have hs : 6 ≤ s := by
      by_contra hlt
      have : 2 ^ s ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h64 : 2 ^ 6 ∣ 2 ^ s := pow_dvd_pow 2 hs
    have : 2 ^ 6 ∣ 480 := hk ▸ dvd_mul_of_dvd_left h64 q
    norm_num at this
