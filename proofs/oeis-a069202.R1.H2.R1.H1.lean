import OMAReductions.R_oeis_a069202_R1_H2_R1

-- Step oeis-a069202.R1.H2.R1.H1: descent on the distance d = |s(n+1) - s(n)|. While two
-- consecutive terms share parity, the next term is their average and d halves (d stays positive).
-- Starting from two even terms, the first parity change is either (odd, even), which is the goal,
-- or (even, odd). In the second case the next term is their odd sum, so the next pair is
-- (odd, odd) with distance s(n) > 0, and the run of averages then ends at an (odd, even) pair.

open OMA.S_oeis_a069202

private theorem s2 (x y n : ℕ) : s x y (n + 2) = if s x y (n + 1) % 2 = s x y n % 2
    then (s x y (n + 1) + s x y n) / 2 else s x y (n + 1) + s x y n := by
  rw [s]

private theorem odd_run (x y : ℕ) : ∀ D n, s x y n % 2 = 1 →
    (s x y (n + 1) - s x y n) + (s x y n - s x y (n + 1)) ≤ D →
    s x y n ≠ s x y (n + 1) → ∃ m, Odd (s x y m) ∧ Even (s x y (m + 1)) := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro n hn hD hne
    by_cases h1 : s x y (n + 1) % 2 = 0
    · exact ⟨n, Nat.odd_iff.mpr hn, Nat.even_iff.mpr h1⟩
    · have e : s x y (n + 1 + 1) = (s x y (n + 1) + s x y n) / 2 := by
        have := s2 x y n
        rw [if_pos (by omega)] at this
        exact this
      exact ih _ (by omega) (n + 1) (by omega) le_rfl (by omega)

private theorem even_run (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : ∀ D n, s x y n % 2 = 0 →
    (s x y (n + 1) - s x y n) + (s x y n - s x y (n + 1)) ≤ D →
    s x y n ≠ s x y (n + 1) → ∃ m, Odd (s x y m) ∧ Even (s x y (m + 1)) := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro n hn hD hne
    have hpos := OMA.R_oeis_a069202_R1.s_pos hx hy n
    by_cases h1 : s x y (n + 1) % 2 = 0
    · have e : s x y (n + 1 + 1) = (s x y (n + 1) + s x y n) / 2 := by
        have := s2 x y n
        rw [if_pos (by omega)] at this
        exact this
      exact ih _ (by omega) (n + 1) h1 le_rfl (by omega)
    · have e : s x y (n + 1 + 1) = s x y (n + 1) + s x y n := by
        have := s2 x y n
        rw [if_neg (by omega)] at this
        exact this
      exact odd_run x y _ (n + 1) (by omega) le_rfl (by omega)

theorem OMA.solution : OMA.R_oeis_a069202_R1_H2_R1.H1 := by
  intro x y hx hy hxy hxe hye
  have h0 : s x y 0 = x := by rw [s]
  have h1 : s x y (0 + 1) = y := by
    show s x y 1 = y
    rw [s]
  exact even_run x y hx hy _ 0 (by rw [h0]; exact Nat.even_iff.mp hxe) le_rfl
    (by rw [h0, h1]; exact hxy)
