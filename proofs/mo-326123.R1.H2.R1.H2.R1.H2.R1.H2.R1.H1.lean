import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: finite check. Every p in the window with p % 8 = 3 has the form 600003 + 8 i with
-- i < 50000; for each one the kernel evaluates 2 ^ ((p - 1) / 2) mod p ^ 4 by binary
-- exponentiation (pm, proved equal to b ^ e % m) and finds it is not p ^ 4 - 1.
-- Credit: @bigdegenenergy

namespace OMA.MO326123Cert4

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

def okp (p : ℕ) : Bool := (pm (p ^ 4) 20 2 ((p - 1) / 2) + 1) % p ^ 4 != 0

def chk (s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => okp (s + 8 * n) && chk s n

theorem chk_spec (s : ℕ) : ∀ n, chk s n = true → ∀ i < n, okp (s + 8 * i) = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact chk_spec s n h.2 i hlt
    · subst heq
      exact h.1

theorem c0 : chk 600003 5000 = true := by
  decide +kernel

theorem c1 : chk 640003 5000 = true := by
  decide +kernel

theorem c2 : chk 680003 5000 = true := by
  decide +kernel

theorem c3 : chk 720003 5000 = true := by
  decide +kernel

theorem c4 : chk 760003 5000 = true := by
  decide +kernel

theorem c5 : chk 800003 5000 = true := by
  decide +kernel

theorem c6 : chk 840003 5000 = true := by
  decide +kernel

theorem c7 : chk 880003 5000 = true := by
  decide +kernel

theorem c8 : chk 920003 5000 = true := by
  decide +kernel

theorem c9 : chk 960003 5000 = true := by
  decide +kernel

theorem key (s n : ℕ) (h : chk s n = true) (i : ℕ) (h1 : s ≤ 600003 + 8 * i)
    (h2 : 600003 + 8 * i < s + 8 * n) (h3 : (600003 + 8 * i - s) % 8 = 0) :
    okp (600003 + 8 * i) = true := by
  have hk := chk_spec s n h ((600003 + 8 * i - s) / 8) (by omega)
  have e : s + 8 * ((600003 + 8 * i - s) / 8) = 600003 + 8 * i := by omega
  rwa [e] at hk

theorem all_ok (i : ℕ) (hi : i < 50000) : okp (600003 + 8 * i) = true := by
  by_cases h0 : i < 5000
  · exact key 600003 5000 c0 i (by omega) (by omega) (by omega)
  by_cases h1 : i < 10000
  · exact key 640003 5000 c1 i (by omega) (by omega) (by omega)
  by_cases h2 : i < 15000
  · exact key 680003 5000 c2 i (by omega) (by omega) (by omega)
  by_cases h3 : i < 20000
  · exact key 720003 5000 c3 i (by omega) (by omega) (by omega)
  by_cases h4 : i < 25000
  · exact key 760003 5000 c4 i (by omega) (by omega) (by omega)
  by_cases h5 : i < 30000
  · exact key 800003 5000 c5 i (by omega) (by omega) (by omega)
  by_cases h6 : i < 35000
  · exact key 840003 5000 c6 i (by omega) (by omega) (by omega)
  by_cases h7 : i < 40000
  · exact key 880003 5000 c7 i (by omega) (by omega) (by omega)
  by_cases h8 : i < 45000
  · exact key 920003 5000 c8 i (by omega) (by omega) (by omega)
  exact key 960003 5000 c9 i (by omega) (by omega) (by omega)

end OMA.MO326123Cert4

open OMA.MO326123Cert4 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p _ h1 h2 h3 hd
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < 50000 ∧ p = 600003 + 8 * i :=
    ⟨(p - 600003) / 8, by omega, by omega⟩
  have hok := all_ok i hi
  have hb : (600003 + 8 * i - 1) / 2 < 2 ^ 20 := by
    have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  unfold okp at hok
  rw [pm_eq _ 20 2 _ hb, Nat.mod_add_mod] at hok
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  rw [hd] at hok
  exact absurd hok (by decide)
