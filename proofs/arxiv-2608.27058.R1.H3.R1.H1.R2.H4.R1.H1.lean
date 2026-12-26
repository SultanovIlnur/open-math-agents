import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1

open Finset

-- Step arxiv-2608.27058.R1.H3.R1.H1.R2.H4.R1.H1: for each prime 47 ≤ p < 101 and even 2 ≤ a ≤ p - 1, the hypotheses p ∣ x.val and
-- p ∣ y.val never both hold. Reducing modulo p, x and y become alternating sums
-- ∑ (-1) ^ j (2 j + b) ^ n with b = 1, n = a and b = 0, n = a + 1. These split into even and odd
-- parts, which the kernel compares modulo p.

namespace OMA.Arxiv260827058Cert

def sm (p b n : ℕ) : ZMod (p ^ 2) :=
  ∑ j ∈ range p, (-1) ^ j * (2 * (j : ZMod (p ^ 2)) + (b : ZMod (p ^ 2)) - p) ^ n

def se (b n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => se b n k + if k % 2 = 0 then (2 * k + b) ^ n else 0

def so (b n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => so b n k + if k % 2 = 0 then 0 else (2 * k + b) ^ n

theorem hdvd (p : ℕ) : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero

theorem split (p b n k : ℕ) :
    (∑ j ∈ range k, (-1) ^ j * (2 * (j : ZMod p) + (b : ZMod p)) ^ n) =
      (se b n k : ZMod p) - (so b n k : ZMod p) := by
  induction k with
  | zero => simp [se, so]
  | succ k ih =>
    rw [sum_range_succ, ih, se, so]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have he : Even k := Nat.even_iff.mpr h
      simp only [h, if_true, he.neg_one_pow]
      push_cast
      ring
    · have ho : Odd k := Nat.odd_iff.mpr h
      simp only [h, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false, ho.neg_one_pow]
      push_cast
      ring

theorem cast_sm (p b n : ℕ) :
    ZMod.castHom (hdvd p) (ZMod p) (sm p b n) = (se b n p : ZMod p) - (so b n p : ZMod p) := by
  rw [← split]
  unfold sm
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_sub, map_add, map_natCast,
    map_ofNat, ZMod.natCast_self, sub_zero]

theorem zero_of_dvd (p : ℕ) (hp : 0 < p) (x : ZMod (p ^ 2)) (h : p ∣ x.val) :
    ZMod.castHom (hdvd p) (ZMod p) x = 0 := by
  haveI : NeZero (p ^ 2) := ⟨by positivity⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr h

theorem mod_eq (p b n : ℕ) (hp : 0 < p) (h : p ∣ (sm p b n).val) : se b n p % p = so b n p % p := by
  have h1 := zero_of_dvd p hp _ h
  rw [cast_sm] at h1
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (sub_eq_zero.mp h1)

def L : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem key : ∀ p < 101, ∀ a < 101, (p ∈ L ∧ 2 ≤ a ∧ a ≤ p - 1 ∧ a % 2 = 0) →
    ¬ (se 1 a p % p = so 1 a p % p ∧ se 0 (a + 1) p % p = so 0 (a + 1) p % p) := by
  decide +kernel

end OMA.Arxiv260827058Cert

open OMA.Arxiv260827058Cert in
theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1.H1 := by
  intro p hp h47 h101 a ha2 hap hea hx hy
  have hL : p ∈ L := by
    interval_cases p <;> first | decide | (exfalso; revert hp; norm_num)
  have hx' := mod_eq p 1 a (by omega) hx
  have hy' := mod_eq p 0 (a + 1) (by omega) hy
  exact (key p h101 a (by omega) ⟨hL, ha2, hap, Nat.even_iff.mp hea⟩ ⟨hx', hy'⟩).elim
