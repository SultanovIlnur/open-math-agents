import OMAReductions.R_oeis_a081169_R2_H1_R1_H2_R1

-- Step oeis-a081169.R2.H1.R1.H2.R1.H1: finite orbit certificate. The three loops (loopEntries) are closed under tmap
-- (kernel check). For every m <= 300 outside loopEntries the orbit of tmap m reaches loopEntries
-- within 100 steps without passing through m (kernel check of a Bool recursion), so no positive
-- iterate of tmap returns to m.

namespace OMA.Sol081169R2_H1

open OMA.S_oeis_a081169

def inL (x : ℕ) : Bool := loopEntries.contains x

def ok (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => inL x || (x != m && ok m f (tmap x))

theorem closed : ∀ x ∈ loopEntries, tmap x ∈ loopEntries := by decide

theorem iter_in (x : ℕ) (hx : x ∈ loopEntries) : ∀ k, tmap^[k] x ∈ loopEntries := by
  intro k
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (closed x hx)

theorem ok_spec (m : ℕ) (hm : m ∉ loopEntries) :
    ∀ f x, ok m f x = true → ∀ k, tmap^[k] x ≠ m := by
  intro f
  induction f with
  | zero => intro x h; simp [ok] at h
  | succ f ih =>
    intro x h k
    simp only [ok, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have hx : x ∈ loopEntries := by simpa [inL] using h
      intro he
      exact hm (he ▸ iter_in x hx k)
    · cases k with
      | zero => exact h1
      | succ k =>
        rw [Function.iterate_succ_apply]
        exact ih _ h2 k

theorem all_ok : (List.range 301).all (fun m => m == 0 || inL m || ok m 100 (tmap m)) = true := by
  decide +kernel

end OMA.Sol081169R2_H1

open OMA.S_oeis_a081169 OMA.Sol081169R2_H1 in
theorem OMA.solution : OMA.R_oeis_a081169_R2_H1_R1_H2_R1.H1 := by
  intro m p hm h1 hp heq
  by_contra hmL
  have hall := all_ok
  rw [List.all_eq_true] at hall
  have h := hall m (List.mem_range.mpr (by omega))
  have hn : inL m = false := by simpa [inL] using hmL
  have h0 : (m == 0) = false := by simp; omega
  rw [h0, hn, Bool.false_or, Bool.false_or] at h
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Function.iterate_succ_apply] at heq
  exact ok_spec m hmL 100 (tmap m) h q heq
