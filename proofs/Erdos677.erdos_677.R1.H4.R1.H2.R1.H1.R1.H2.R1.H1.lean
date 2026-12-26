import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1: finite check. lcmInterval n 6 = lcm(n+1, ..., n+6); the kernel checks every
-- pair n + 6 <= m <= 300 with 60 not dividing m - n and finds the two lcms different.

open Finset

private def f (n : ℕ) : ℕ := (Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (Nat.lcm (n + 4) (Nat.lcm (n + 5) (n + 6))))))

private theorem lcmI (n : ℕ) : Finset.lcmInterval n 6 = f n := by
  have hs : Finset.Ioc n (n + 6) = {n + 1, n + 2, n + 3, n + 4, n + 5, n + 6} := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  simp [Finset.lcmInterval, hs, f]
  rfl

private theorem l0 : Finset.lcmInterval 0 5 = 60 := by
  decide +kernel

private def okm (m : ℕ) : Bool :=
  (List.range m).all fun n => decide (m < n + 6) || (m - n) % 60 == 0 || f m != f n

private theorem all_ok : (List.range 301).all okm = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m n hm hnm hd heq
  rw [lcmI, lcmI] at heq
  have h1 := List.all_eq_true.mp all_ok m (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h2
  rcases h2 with (h2 | h2) | h2
  · omega
  · exact hd (by rw [l0]; exact Nat.dvd_of_mod_eq_zero h2)
  · exact h2 heq
