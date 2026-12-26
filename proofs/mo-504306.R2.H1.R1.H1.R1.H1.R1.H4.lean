import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1

-- Step: for a monic cubic the discriminant is b^2 c^2 - 4 c^3 - 4 b^3 d - 27 d^2 + 18 b c d; with
-- H = max 1 |b| |c| |d| ≥ 1 each monomial is at most H^4 in absolute value, and 1+4+4+27+18 = 54.

open scoped BigOperators Polynomial

namespace OMA.Mo504306CertH4

theorem discr_le : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1.H4 := by
  intro P ha
  set H := max 1 (max P.b.natAbs (max P.c.natAbs P.d.natAbs)) with hH
  have h1 : 1 ≤ H := le_max_left _ _
  have hb : P.b.natAbs ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc : P.c.natAbs ≤ H :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hd : P.d.natAbs ≤ H :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h1' : (1 : ℤ) ≤ (H : ℤ) := by exact_mod_cast h1
  have hb' : |P.b| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hb
  have hc' : |P.c| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hc
  have hd' : |P.d| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hd
  have h34 : (H : ℤ) ^ 3 ≤ (H : ℤ) ^ 4 := pow_le_pow_right₀ h1' (by norm_num)
  have h24 : (H : ℤ) ^ 2 ≤ (H : ℤ) ^ 4 := pow_le_pow_right₀ h1' (by norm_num)
  have m1 : |P.b ^ 2 * P.c ^ 2| ≤ (H : ℤ) ^ 4 := by
    rw [abs_mul, abs_pow, abs_pow]
    calc |P.b| ^ 2 * |P.c| ^ 2 ≤ (H : ℤ) ^ 2 * (H : ℤ) ^ 2 := by gcongr
      _ = (H : ℤ) ^ 4 := by ring
  have m2 : |P.c ^ 3| ≤ (H : ℤ) ^ 4 := by
    rw [abs_pow]
    calc |P.c| ^ 3 ≤ (H : ℤ) ^ 3 := by gcongr
      _ ≤ (H : ℤ) ^ 4 := h34
  have m3 : |P.b ^ 3 * P.d| ≤ (H : ℤ) ^ 4 := by
    rw [abs_mul, abs_pow]
    calc |P.b| ^ 3 * |P.d| ≤ (H : ℤ) ^ 3 * (H : ℤ) := by gcongr
      _ = (H : ℤ) ^ 4 := by ring
  have m4 : |P.d ^ 2| ≤ (H : ℤ) ^ 4 := by
    rw [abs_pow]
    calc |P.d| ^ 2 ≤ (H : ℤ) ^ 2 := by gcongr
      _ ≤ (H : ℤ) ^ 4 := h24
  have m5 : |P.b * P.c * P.d| ≤ (H : ℤ) ^ 4 := by
    rw [abs_mul, abs_mul]
    calc |P.b| * |P.c| * |P.d| ≤ (H : ℤ) * (H : ℤ) * (H : ℤ) := by gcongr
      _ = (H : ℤ) ^ 3 := by ring
      _ ≤ (H : ℤ) ^ 4 := h34
  have e : P.discr = P.b ^ 2 * P.c ^ 2 - 4 * P.c ^ 3 - 4 * (P.b ^ 3 * P.d) - 27 * P.d ^ 2 +
      18 * (P.b * P.c * P.d) := by
    rw [Cubic.discr, ha]
    ring
  obtain ⟨l1, u1⟩ := abs_le.mp m1
  obtain ⟨l2, u2⟩ := abs_le.mp m2
  obtain ⟨l3, u3⟩ := abs_le.mp m3
  obtain ⟨l4, u4⟩ := abs_le.mp m4
  obtain ⟨l5, u5⟩ := abs_le.mp m5
  have hab : |P.discr| ≤ 54 * (H : ℤ) ^ 4 := by
    rw [e, abs_le]
    constructor <;> linarith
  have hfin : ((P.discr.natAbs : ℕ) : ℤ) ≤ ((54 * H ^ 4 : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact hab
  exact_mod_cast hfin

end OMA.Mo504306CertH4

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1.H4 := OMA.Mo504306CertH4.discr_le
