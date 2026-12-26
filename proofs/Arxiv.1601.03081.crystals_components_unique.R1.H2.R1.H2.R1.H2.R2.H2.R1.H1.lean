import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- Step Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1: a finite search. From k q < 2 D and q ≥ 4 we get k ≤ D / 2 and q ≤ 2 D / k, and the two
-- bounds on p q k ^ 2 pin p to P - 2, P - 1 or P, where P = ((2 D) ^ 2 - 1) / (q k ^ 2). The kernel
-- checks every such tuple and finds none satisfying the conditions.

namespace OMA.Crystals0805Cert

def C (D k p q : ℕ) : Prop :=
  32 < D ∧ D ≤ 128 ∧ k % 2 = 1 ∧ 4 ≤ q ∧ q < p ∧
    k*q < 2*D ∧ p*q*k^2 < (2*D)^2 ∧ (2*D)^2 ≤ (p+3)*q*k^2 ∧ (
    let A := 2*D
    let e := A^2-p*q*k^2
    let u := p*(A+k*q)
    let v := q*(A+k*p)
    let X := u/e
    let Y := v/e
    let s := D*X
    let t := D*Y
    let n := A*k*X*Y-1
    let R := (s^2-n).sqrt
    let T := (t^2-n).sqrt
    let a := s-R
    let b := t-T
    let g := a.gcd b
    0 < e ∧ u % e = 0 ∧ v % e = 0 ∧ X.gcd Y = 1 ∧
      R^2+n=s^2 ∧ T^2+n=t^2 ∧ 1 < g ∧ 3*g ≤ a ∧ a < b ∧ A ∣ (b/g)^2-(a/g)^2)

instance (D k p q : ℕ) : Decidable (C D k p q) := by unfold C; infer_instance

def P (D k q : ℕ) : ℕ := ((2*D)^2 - 1) / (q*k^2)

theorem table : ∀ D < 129, ∀ k < D / 2 + 1, ∀ q < 2 * D / k + 1, ∀ j < 3,
    ¬ C D k (P D k q - j) q := by
  decide +kernel

end OMA.Crystals0805Cert

open OMA.Crystals0805Cert in
theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro D k p q h1 h2 h3 h4 h5 h6 h7 h8 hin
  have hk0 : 0 < k := by omega
  have hk4 : k * 4 ≤ k * q := Nat.mul_le_mul_left k h4
  have hk : k < D / 2 + 1 := by omega
  have hq : q < 2 * D / k + 1 := by
    have : q ≤ 2 * D / k := (Nat.le_div_iff_mul_le hk0).mpr (by rw [Nat.mul_comm]; omega)
    omega
  have hm : 0 < q * k ^ 2 := by positivity
  have hpP : p ≤ P D k q := by
    unfold P
    apply (Nat.le_div_iff_mul_le hm).mpr
    have : p * (q * k ^ 2) = p * q * k ^ 2 := by ring
    omega
  have hPp : P D k q < p + 3 := by
    unfold P
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    have : (p + 3) * (q * k ^ 2) = (p + 3) * q * k ^ 2 := by ring
    omega
  have hc : C D k (P D k q - (P D k q - p)) q := by
    rw [show P D k q - (P D k q - p) = p by omega]
    unfold C
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hin⟩
  exact table D (by omega) k hk q hq (P D k q - p) (by omega) hc
