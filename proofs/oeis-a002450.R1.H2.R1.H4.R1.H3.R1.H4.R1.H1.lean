import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H4_R1

-- Step: the window is empty. For n ≤ 301 the residue n % 131072 is n itself, and every listed
-- residue is at least 106975, so n % 131072 is not in the list (the kernel checks the bound on the list).

namespace OMA.Collatz106975

theorem no_small {n : ℕ} {L : List ℕ} (hL : ∀ x ∈ L, 302 ≤ x) (hn : n ≤ 301)
    (h : n % 131072 ∈ L) : False := by
  have h1 := hL _ h
  have h2 : n % 131072 ≤ n := Nat.mod_le n 131072
  omega

end OMA.Collatz106975

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro n _ hn _ hmem
  exact (OMA.Collatz106975.no_small (by decide +kernel) hn hmem).elim
