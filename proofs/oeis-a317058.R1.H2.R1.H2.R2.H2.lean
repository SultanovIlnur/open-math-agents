import OMAReductions.R_oeis_a317058_R1_H2_R1_H2_R2

-- Step oeis-a317058.R1.H2.R1.H2.R2.H2: write m = p q with p = minFac m and q = m / p prime. Squarefreeness gives p < q, and
-- m odd gives p ≥ 3. From q - 1 ∣ m - 1 = p (q - 1) + (p - 1) we get q - 1 ∣ p - 1, but
-- 0 < p - 1 < q - 1.

theorem OMA.solution : OMA.R_oeis_a317058_R1_H2_R1_H2_R2.H2 := by
  intro m hm hnp hsq hodd hq h
  have hm1 : m ≠ 1 := by omega
  have hp := Nat.minFac_prime hm1
  have hpm := Nat.minFac_dvd m
  have hmin : ∀ d, 2 ≤ d → d ∣ m → m.minFac ≤ d := fun d h1 h2 => Nat.minFac_le_of_dvd h1 h2
  generalize m.minFac = p at hp hpm hq hmin
  obtain ⟨q, hqm⟩ := hpm
  have hqd : m / p = q := by rw [hqm, Nat.mul_div_cancel_left _ hp.pos]
  rw [hqd] at hq
  subst hqm
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hodd (even_two_mul q)
  have hle : p ≤ q := hmin q hq.two_le (dvd_mul_left q p)
  have hne : p ≠ q := by
    rintro rfl
    have := hsq p ⟨1, by ring⟩
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
  have h1 := (h q hq (dvd_mul_left q p)).1
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpq : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have hsplit : p * q - 1 = p * (q - 1) + (p - 1) := by
    zify [hpq, show 1 ≤ q by omega, show 1 ≤ p by omega]
    ring
  rw [hsplit] at h1
  have h2 : q - 1 ∣ p - 1 := (Nat.dvd_add_right (Dvd.intro_left p rfl)).mp h1
  have h3 := Nat.le_of_dvd (by omega) h2
  omega
