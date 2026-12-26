import OMAReductions.R_oeis_a006960_R1_H2_R1_H3_R1

-- Step: the single case k = 201. Nat.digits is replaced by dg, a digit list with fuel (dg_self:
-- fuel n + 1 suffices), so the kernel can iterate reverse-and-add 201 times from 196 and see
-- that the resulting 89-digit number is not a palindrome.

namespace OMA.DigitsFuel

def dg (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % b) :: dg b f (n / b)

theorem dg_eq (b : ℕ) (hb : 2 ≤ b) : ∀ f n, n < b ^ f → dg b f n = Nat.digits b n := by
  intro f
  induction f with
  | zero => intro n h; simp at h; subst h; simp [dg]
  | succ f ih =>
    intro n h
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · rw [dg, if_neg h0, Nat.digits_def' (by omega) (Nat.pos_of_ne_zero h0)]
      congr 1
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact h

theorem dg_self (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : dg b (n + 1) n = Nat.digits b n :=
  dg_eq b hb _ _ (lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.lt_pow_self (by omega)).le)

end OMA.DigitsFuel

open OMA.DigitsFuel in
theorem OMA.solution : OMA.R_oeis_a006960_R1_H2_R1_H3_R1.H1 := by
  intro k _ _ h
  subst h
  have e : OMA.S_oeis_a006960.revAdd = fun n => n + Nat.ofDigits 10 (dg 10 (n + 1) n).reverse := by
    funext n
    rw [OMA.S_oeis_a006960.revAdd, OMA.S_oeis_a006960.reverse, dg_self 10 (by norm_num)]
  unfold OMA.S_oeis_a006960.IsPalindrome
  rw [e, ← dg_self 10 (by norm_num)]
  decide +kernel
