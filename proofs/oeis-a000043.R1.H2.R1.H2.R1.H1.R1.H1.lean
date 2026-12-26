import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasLehmer

-- Step oeis-a000043.R1.H2.R1.H2.R1.H1.R1.H1: finite check over primes 101 <= p <= 300 with p % 4 = 3. For p = 107, 127 the
-- number 2^p - 1 is prime (Lucas-Lehmer, Mathlib norm_num extension). For every other such prime
-- the base-((p-1)/2) Fermat condition fails, checked by the kernel with binary exponentiation
-- (pm, proved equal to b ^ e % m).

namespace OMA.A000043Cert2

def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pm m fuel (b ^ 2 % m) (e / 2) * b % m
    else pm m fuel (b ^ 2 % m) (e / 2)

theorem pm_eq (m : ℕ) : ∀ fuel b e, e < 2 ^ fuel → pm m fuel b e = b ^ e % m
  | 0, b, e, h => by
    have he : e = 0 := by simpa using h
    subst he
    simp [pm]
  | fuel + 1, b, e, h => by
    have h2 : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at h
      omega
    have ih := pm_eq m fuel (b ^ 2 % m) (e / 2) h2
    unfold pm
    split_ifs with h0 h1
    · subst h0
      simp
    · rw [ih, ← Nat.pow_mod, Nat.mod_mul_mod]
      have hb : b ^ e = (b ^ 2) ^ (e / 2) * b := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [hb]
    · rw [ih, ← Nat.pow_mod]
      have hb : b ^ e = (b ^ 2) ^ (e / 2) := by
        rw [← pow_mul]
        congr 1
        omega
      rw [hb]

theorem fermat_fail (p a : ℕ) (hp : p ≤ 300)
    (h : (pm (2 ^ p - 1) 300 a (2 ^ p - 2) == 1 % (2 ^ p - 1)) = false) :
    ¬ a ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] := by
  intro hm
  unfold Nat.ModEq at hm
  have he : 2 ^ p - 2 < 2 ^ 300 :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos p) (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) hp)
  rw [← pm_eq _ 300 _ _ he] at hm
  rw [hm] at h
  simp at h

end OMA.A000043Cert2

open OMA.A000043Cert2 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p hp hpr h101 h4 hsq hmod hq
  interval_cases p
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 103 ((103 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact lucas_lehmer_sufficiency 107 (by norm_num) (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 131 ((131 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 139 ((139 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 151 ((151 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 163 ((163 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 167 ((167 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 179 ((179 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 191 ((191 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 199 ((199 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 211 ((211 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 223 ((223 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 227 ((227 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 239 ((239 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 251 ((251 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 263 ((263 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 271 ((271 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hmod (fermat_fail 283 ((283 - 1) / 2) (by norm_num) (by decide +kernel))
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd h4 (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
