import OMAReductions.R_NLSCritical_NLS_apriori_R1_H1_R1
import Mathlib

/-
Proof of `NLSCritical.NLS_apriori.R1.H1.R1.H1`

Establishes the Sobolev embedding step `X r <= A * Y r` with explicit constant `A = 20 / 3`:
1. Smooth Frechet derivative bound for `z -> ‖z‖^(20/3) = (z.re^2 + z.im^2)^(10/3)`.
2. 1D Fundamental Theorem of Calculus along each coordinate axis in `R^3` with Schwartz decay at
   `-infty`, bounding `‖f x‖^(20/3)` by each of the three 1D coordinate integrals of
   `G x = (20/3) * ‖f x‖^(17/3) * ‖fderiv R f x‖`.
3. 3D Loomis-Whitney inequality via Fubini on `R x (R x R)` and three applications of
   Cauchy-Schwarz, yielding `∫ ‖f‖^10 <= (∫ G)^(3/2)`.
4. Holder inequality with `theta = 17/30` giving `∫ ‖f‖^10 <= (20/3)^10 * (∫ ‖Df‖^(30/13))^(13/3)`.
5. Integration over `t in Icc (-r) r` and taking the tenth root.
-/

namespace OMA.Proof_NLSCritical_R1_H1_R1_H1

open Set MeasureTheory EuclideanGeometry Filter
open scoped BigOperators ContDiff Topology

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma hasFDerivAt_norm_rpow_20_3 (z : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ,
      HasFDerivAt (fun w : ℂ => ‖w‖ ^ (20 / 3 : ℝ)) L z ∧
      ‖L‖ ≤ (20 / 3 : ℝ) * ‖z‖ ^ (17 / 3 : ℝ) := by
  have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h2 := ((hre.pow 2).add (him.pow 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun w => norm_sq_eq_re_sq_add_im_sq w)
  have hrpow : HasDerivAt (fun t : ℝ => t ^ (10 / 3 : ℝ))
      ((10 / 3 : ℝ) * (‖z‖ ^ 2) ^ ((10 / 3 : ℝ) - 1)) (‖z‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inr (by norm_num : (1 : ℝ) ≤ 10 / 3))
  have hcomp := (hrpow.comp_hasFDerivAt z h2).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by
      change ‖w‖ ^ (20 / 3 : ℝ) = (‖w‖ ^ 2) ^ (10 / 3 : ℝ)
      rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num)
  refine ⟨_, hcomp, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Real.norm_eq_abs]
  have hcs : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
    have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
      have hz := norm_sq_eq_re_sq_add_im_sq z
      have hw := norm_sq_eq_re_sq_add_im_sq w
      rw [mul_pow, hz, hw]
      nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
    have hnn : 0 ≤ ‖z‖ * ‖w‖ := by positivity
    nlinarith [sq_abs (z.re * w.re + z.im * w.im), abs_nonneg (z.re * w.re + z.im * w.im)]
  have hpow : (‖z‖ ^ 2) ^ ((10 / 3 : ℝ) - 1) * ‖z‖ = ‖z‖ ^ (17 / 3 : ℝ) := by
    by_cases hz : ‖z‖ = 0
    · simp [hz, Real.zero_rpow (by norm_num : (17 / 3 : ℝ) ≠ 0)]
    · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      conv_lhs => rhs; rw [← Real.rpow_one ‖z‖]
      rw [← Real.rpow_add hzpos]
      norm_num
  have hrew : 10 / 3 * (‖z‖ ^ 2) ^ (10 / 3 - 1 : ℝ) * (2 * z.re * w.re + 2 * z.im * w.im) =
      (20 / 3 : ℝ) * (‖z‖ ^ 2) ^ ((10 / 3 : ℝ) - 1) * (z.re * w.re + z.im * w.im) := by ring
  rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (20 / 3 : ℝ) * (‖z‖ ^ 2) ^ ((10 / 3 : ℝ) - 1))]
  calc
    (20 / 3 : ℝ) * (‖z‖ ^ 2) ^ ((10 / 3 : ℝ) - 1) * |z.re * w.re + z.im * w.im|
        ≤ (20 / 3 : ℝ) * (‖z‖ ^ 2) ^ ((10 / 3 : ℝ) - 1) * (‖z‖ * ‖w‖) := by gcongr
    _ = (20 / 3 : ℝ) * ((‖z‖ ^ 2) ^ ((10 / 3 : ℝ) - 1) * ‖z‖) * ‖w‖ := by ring
    _ = (20 / 3 : ℝ) * ‖z‖ ^ (17 / 3 : ℝ) * ‖w‖ := by rw [hpow]

private lemma integral_rpow_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hab : Integrable (fun x => (a x) ^ θ * (b x) ^ (1 - θ)) μ) :
    ∫ x, (a x) ^ θ * (b x) ^ (1 - θ) ∂μ ≤
      (∫ x, a x ∂μ) ^ θ * (∫ x, b x ∂μ) ^ (1 - θ) := by
  set A := ∫ x, a x ∂μ
  set B := ∫ x, b x ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg ha_nn
  have hB_nn : 0 ≤ B := integral_nonneg hb_nn
  by_cases hA0 : A = 0
  · have ha_ae : a =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg ha_nn ha).mp hA0
    have hzero : (fun x => (a x) ^ θ * (b x) ^ (1 - θ)) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [ha_ae] with x hx
      simp [hx, Real.zero_rpow hθ0.ne']
    rw [integral_congr_ae hzero, integral_zero, hA0, Real.zero_rpow hθ0.ne', zero_mul]
  · by_cases hB0 : B = 0
    · have hb_ae : b =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hb_nn hb).mp hB0
      have hzero : (fun x => (a x) ^ θ * (b x) ^ (1 - θ)) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hb_ae] with x hx
        simp [hx, Real.zero_rpow (sub_pos.mpr hθ1).ne']
      rw [integral_congr_ae hzero, integral_zero, hB0, Real.zero_rpow (sub_pos.mpr hθ1).ne', mul_zero]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hAB_pos : 0 < A ^ θ * B ^ (1 - θ) := by positivity
      have hpt : ∀ x, (a x) ^ θ * (b x) ^ (1 - θ) / (A ^ θ * B ^ (1 - θ)) ≤
          θ * (a x / A) + (1 - θ) * (b x / B) := by
        intro x
        have hy := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_nonneg.mpr hθ1.le)
          (div_nonneg (ha_nn x) hA_pos.le) (div_nonneg (hb_nn x) hB_pos.le) (by ring)
        rw [Real.div_rpow (ha_nn x) hA_pos.le, Real.div_rpow (hb_nn x) hB_pos.le] at hy
        calc
          (a x) ^ θ * (b x) ^ (1 - θ) / (A ^ θ * B ^ (1 - θ))
              = (a x) ^ θ / A ^ θ * ((b x) ^ (1 - θ) / B ^ (1 - θ)) := by ring
          _ ≤ θ * (a x / A) + (1 - θ) * (b x / B) := hy
      have hint_lhs : Integrable (fun x => (a x) ^ θ * (b x) ^ (1 - θ) / (A ^ θ * B ^ (1 - θ))) μ :=
        hab.div_const _
      have hint_rhs : Integrable (fun x => θ * (a x / A) + (1 - θ) * (b x / B)) μ :=
        ((ha.div_const A).const_mul θ).add ((hb.div_const B).const_mul (1 - θ))
      have hint_le := integral_mono hint_lhs hint_rhs hpt
      rw [integral_div] at hint_le
      rw [integral_add ((ha.div_const A).const_mul θ) ((hb.div_const B).const_mul (1 - θ)),
        integral_const_mul, integral_const_mul, integral_div, integral_div] at hint_le
      have hrhs_eq : θ * (A / A) + (1 - θ) * (B / B) = 1 := by
        rw [div_self hA_pos.ne', div_self hB_pos.ne']
        ring
      change (∫ x, (a x) ^ θ * (b x) ^ (1 - θ) ∂μ) / (A ^ θ * B ^ (1 - θ)) ≤
        θ * (A / A) + (1 - θ) * (B / B) at hint_le
      rw [hrhs_eq] at hint_le
      exact (div_le_one hAB_pos).mp hint_le

private lemma integral_sqrt_mul_sqrt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
    (ha : Integrable a μ) (hb : Integrable b μ) :
    ∫ x, (a x) ^ (1 / 2 : ℝ) * (b x) ^ (1 / 2 : ℝ) ∂μ ≤
      (∫ x, a x ∂μ) ^ (1 / 2 : ℝ) * (∫ x, b x ∂μ) ^ (1 / 2 : ℝ) := by
  have hab : Integrable (fun x => (a x) ^ (1 / 2 : ℝ) * (b x) ^ (1 / 2 : ℝ)) μ := by
    have hdom : Integrable (fun x => (1 / 2 : ℝ) * a x + (1 / 2 : ℝ) * b x) μ :=
      (ha.const_mul _).add (hb.const_mul _)
    have hmeas : AEStronglyMeasurable (fun x => (a x) ^ (1 / 2 : ℝ) * (b x) ^ (1 / 2 : ℝ)) μ :=
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        ha.aestronglyMeasurable).mul
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        hb.aestronglyMeasurable)
    refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (ha_nn x) _) (Real.rpow_nonneg (hb_nn x) _))]
    exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
      (ha_nn x) (hb_nn x) (by norm_num)
  have h := integral_rpow_mul_rpow_le (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    ha_nn hb_nn ha hb (by rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact hab)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact h

private lemma schwartz_norm_rpow_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SchwartzMap (ℝ^3) E) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x : ℝ^3 => ‖g x‖ ^ p) volume := by
  set C : ℝ := SchwartzMap.seminorm ℝ 0 0 g
  have hC_nn : 0 ≤ C := apply_nonneg _ _
  have hbd : ∀ x : ℝ^3, ‖g x‖ ≤ C := fun x => by
    have h := SchwartzMap.le_seminorm ℝ 0 0 g x
    simpa [C] using h
  have hdom : Integrable (fun x : ℝ^3 => C ^ (p - 1) * ‖g x‖) volume :=
    g.integrable.norm.const_mul (C ^ (p - 1))
  have hmeas : AEStronglyMeasurable (fun x : ℝ^3 => ‖g x‖ ^ p) volume :=
    (g.continuous.norm.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hp1 : 0 ≤ p - 1 := by linarith
  by_cases hgx : ‖g x‖ = 0
  · rw [hgx, Real.zero_rpow (by linarith), mul_zero]
  · have hgx_pos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgx)
    have hsplit : ‖g x‖ ^ p = ‖g x‖ ^ (p - 1) * ‖g x‖ := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hgx_pos, Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hbd x) hp1) (norm_nonneg _)

private noncomputable def e3 : ℝ^3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow)))

private lemma measurePreserving_e3 :
    MeasurePreserving e3 (volume : Measure (ℝ^3))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have h1 : MeasurePreserving
      ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  exact (h3.comp h2).comp h1

private lemma e3_symm_coord (a b c : ℝ) :
    e3.symm (a, (b, c)) 0 = a ∧ e3.symm (a, (b, c)) 1 = b ∧ e3.symm (a, (b, c)) 2 = c := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [e3, EuclideanSpace.equiv, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow,
      MeasurableEquiv.piFinTwo, MeasurableEquiv.prodCongr, piFinTwoEquiv, Fin.cons]; try rfl)

private lemma e3_symm_eq_add_smul_0 (a b c : ℝ) :
    e3.symm (a, (b, c)) = e3.symm (0, (b, c)) + a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [e3_symm_coord]

private lemma e3_symm_eq_add_smul_1 (a b c : ℝ) :
    e3.symm (a, (b, c)) = e3.symm (a, (0, c)) + b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [e3_symm_coord]

private lemma e3_symm_eq_add_smul_2 (a b c : ℝ) :
    e3.symm (a, (b, c)) = e3.symm (a, (b, 0)) + c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [e3_symm_coord]

private lemma line_integrable_of_schwartz (f : SchwartzMap (ℝ^3) ℂ) (x₀ : ℝ^3) (j : Fin 3) :
    let G : ℝ^3 → ℝ := fun x => (20 / 3 : ℝ) * ‖f x‖ ^ (17 / 3 : ℝ) * ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖
    Integrable (fun s : ℝ => G (x₀ + s • EuclideanSpace.single j (1 : ℝ))) volume := by
  intro G
  let line : ℝ → ℝ^3 := fun s => x₀ + s • EuclideanSpace.single j (1 : ℝ)
  have hline_cont : Continuous line :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnorm_ge : ∀ s : ℝ, |s| - ‖x₀‖ ≤ ‖line s‖ := by
    intro s
    have h1 : ‖s • EuclideanSpace.single j (1 : ℝ)‖ = |s| := by
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    have h2 : ‖line s - x₀‖ ≤ ‖line s‖ + ‖x₀‖ := norm_sub_le (line s) x₀
    have h3 : line s - x₀ = s • EuclideanSpace.single j (1 : ℝ) := by
      dsimp [line]; abel
    rw [h3, h1] at h2
    linarith
  obtain ⟨C0, hC0⟩ := f.decay' 0 0
  obtain ⟨C2, hC2⟩ := f.decay' 2 0
  obtain ⟨D0, hD0⟩ := (SchwartzMap.fderivCLM ℝ (ℝ^3) ℂ f).decay' 0 0
  have hC0_nn : 0 ≤ C0 := le_trans (by positivity) (hC0 0)
  have hC2_nn : 0 ≤ C2 := le_trans (by positivity) (hC2 0)
  have hD0_nn : 0 ≤ D0 := le_trans (by positivity) (hD0 0)
  have hf_bd0 : ∀ x : ℝ^3, ‖f x‖ ≤ C0 := fun x => by
    have h := hC0 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have hf_bd2 : ∀ x : ℝ^3, ‖x‖ ^ 2 * ‖f x‖ ≤ C2 := fun x => by
    have h := hC2 x
    simp only [norm_iteratedFDeriv_zero] at h
    exact h
  have hdf_bd : ∀ x : ℝ^3, ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ≤ D0 := fun x => by
    have h := hD0 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have hG_cont : Continuous (fun s : ℝ => G (line s)) := by
    have h1 : Continuous (fun s : ℝ => ‖f (line s)‖ ^ (17 / 3 : ℝ)) :=
      ((f.continuous.comp hline_cont).norm).rpow_const (fun _ => Or.inr (by norm_num))
    have h2 : Continuous (fun s : ℝ => ‖fderiv ℝ (f : ℝ^3 → ℂ) (line s)‖) :=
      ((SchwartzMap.fderivCLM ℝ (ℝ^3) ℂ f).continuous.comp hline_cont).norm
    exact (continuous_const.mul h1).mul h2
  set M : ℝ := (20 / 3 : ℝ) * C0 ^ (14 / 3 : ℝ) * D0 * max C0 (8 * C2) * (1 + (2 * ‖x₀‖ + 1) ^ 2)
  have hdom : Integrable (fun s : ℝ => M * (1 + s ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul M
  refine hdom.mono' hG_cont.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (by dsimp [G]; positivity)]
  have h17 : ‖f (line s)‖ ^ (17 / 3 : ℝ) ≤ C0 ^ (14 / 3 : ℝ) * ‖f (line s)‖ := by
    by_cases h0 : ‖f (line s)‖ = 0
    · simp [h0, Real.zero_rpow (by norm_num : (17 / 3 : ℝ) ≠ 0)]
    · have hpos : 0 < ‖f (line s)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsp : ‖f (line s)‖ ^ (17 / 3 : ℝ) = ‖f (line s)‖ ^ (14 / 3 : ℝ) * ‖f (line s)‖ := by
        conv_lhs => rw [show (17 / 3 : ℝ) = (14 / 3 : ℝ) + 1 by norm_num]
        rw [Real.rpow_add hpos, Real.rpow_one]
      rw [hsp]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hf_bd0 _) (by norm_num)) (norm_nonneg _)
  have hf_inv : ‖f (line s)‖ ≤ max C0 (8 * C2) * (1 + (2 * ‖x₀‖ + 1) ^ 2) * (1 + s ^ 2)⁻¹ := by
    by_cases hs : |s| ≤ 2 * ‖x₀‖ + 1
    · have hsq : s ^ 2 ≤ (2 * ‖x₀‖ + 1) ^ 2 := by
        rw [← sq_abs s]
        exact pow_le_pow_left₀ (abs_nonneg s) hs 2
      have h1 : (1 : ℝ) ≤ (1 + (2 * ‖x₀‖ + 1) ^ 2) * (1 + s ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        linarith
      calc
        ‖f (line s)‖ ≤ C0 := hf_bd0 _
        _ ≤ max C0 (8 * C2) := le_max_left _ _
        _ = max C0 (8 * C2) * 1 := (mul_one _).symm
        _ ≤ max C0 (8 * C2) * ((1 + (2 * ‖x₀‖ + 1) ^ 2) * (1 + s ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (le_trans hC0_nn (le_max_left _ _))
        _ = max C0 (8 * C2) * (1 + (2 * ‖x₀‖ + 1) ^ 2) * (1 + s ^ 2)⁻¹ := by ring
    · push Not at hs
      have hhalf : |s| / 2 ≤ ‖line s‖ := by
        have := hnorm_ge s
        linarith
      have hsq1 : (|s| / 2) ^ 2 ≤ ‖line s‖ ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
      have hge1 : (1 : ℝ) ≤ |s| := by linarith [norm_nonneg x₀]
      have hsq3 : 1 + s ^ 2 ≤ 8 * ‖line s‖ ^ 2 := by
        have h1s : (1 : ℝ) ≤ s ^ 2 := by nlinarith [sq_abs s]
        have h4s : s ^ 2 / 4 ≤ ‖line s‖ ^ 2 := by
          rw [div_pow, sq_abs] at hsq1
          linarith
        linarith
      have h8C2 : ‖f (line s)‖ ≤ 8 * C2 * (1 + s ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc
          ‖f (line s)‖ * (1 + s ^ 2) ≤ ‖f (line s)‖ * (8 * ‖line s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq3 (norm_nonneg _)
          _ = 8 * (‖line s‖ ^ 2 * ‖f (line s)‖) := by ring
          _ ≤ 8 * C2 := by linarith [hf_bd2 (line s)]
      have hfac : (1 : ℝ) ≤ 1 + (2 * ‖x₀‖ + 1) ^ 2 := by linarith [sq_nonneg (2 * ‖x₀‖ + 1)]
      calc
        ‖f (line s)‖ ≤ 8 * C2 * (1 + s ^ 2)⁻¹ := h8C2
        _ ≤ max C0 (8 * C2) * (1 + s ^ 2)⁻¹ := by
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = max C0 (8 * C2) * 1 * (1 + s ^ 2)⁻¹ := by ring
        _ ≤ max C0 (8 * C2) * (1 + (2 * ‖x₀‖ + 1) ^ 2) * (1 + s ^ 2)⁻¹ := by
            gcongr
  calc
    G (line s) = (20 / 3 : ℝ) * ‖f (line s)‖ ^ (17 / 3 : ℝ) * ‖fderiv ℝ (f : ℝ^3 → ℂ) (line s)‖ := rfl
    _ ≤ (20 / 3 : ℝ) * (C0 ^ (14 / 3 : ℝ) * ‖f (line s)‖) * D0 := by
        have h20 : (0 : ℝ) ≤ 20 / 3 := by norm_num
        have h1 := mul_le_mul_of_nonneg_left h17 h20
        exact mul_le_mul h1 (hdf_bd (line s)) (norm_nonneg _) (by positivity)
    _ ≤ (20 / 3 : ℝ) * (C0 ^ (14 / 3 : ℝ) *
          (max C0 (8 * C2) * (1 + (2 * ‖x₀‖ + 1) ^ 2) * (1 + s ^ 2)⁻¹)) * D0 := by
        gcongr
    _ = M * (1 + s ^ 2)⁻¹ := by dsimp [M]; ring

private lemma line_bound_of_schwartz (f : SchwartzMap (ℝ^3) ℂ) (x₀ : ℝ^3) (j : Fin 3) (t : ℝ) :
    let line : ℝ → ℝ^3 := fun s => x₀ + s • EuclideanSpace.single j (1 : ℝ)
    let G : ℝ^3 → ℝ := fun x => (20 / 3 : ℝ) * ‖f x‖ ^ (17 / 3 : ℝ) * ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖
    ‖f (line t)‖ ^ (20 / 3 : ℝ) ≤ ∫ s : ℝ, G (line s) := by
  intro line G
  let φ : ℝ → ℝ := fun s => ‖f (line s)‖ ^ (20 / 3 : ℝ)
  have hline_deriv : ∀ s : ℝ,
      HasDerivAt line (EuclideanSpace.single j (1 : ℝ)) s := fun s => by
    have h1 := (hasDerivAt_id s).smul_const (EuclideanSpace.single j (1 : ℝ))
    have h2 := h1.const_add x₀
    simpa [line] using h2
  have hφ_deriv : ∀ s : ℝ, ∃ d : ℝ, HasDerivAt φ d s ∧ |d| ≤ G (line s) := by
    intro s
    obtain ⟨L, hL, hLnorm⟩ := hasFDerivAt_norm_rpow_20_3 (f (line s))
    have hf_d : HasFDerivAt (f : ℝ^3 → ℂ) (fderiv ℝ (f : ℝ^3 → ℂ) (line s)) (line s) :=
      f.differentiableAt.hasFDerivAt
    have hcomp1 : HasFDerivAt (fun x : ℝ^3 => ‖f x‖ ^ (20 / 3 : ℝ))
        (L.comp (fderiv ℝ (f : ℝ^3 → ℂ) (line s))) (line s) := hL.comp (line s) hf_d
    have hcomp2 : HasDerivAt φ
        ((L.comp (fderiv ℝ (f : ℝ^3 → ℂ) (line s))) (EuclideanSpace.single j (1 : ℝ))) s :=
      hcomp1.comp_hasDerivAt s (hline_deriv s)
    refine ⟨_, hcomp2, ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      ‖(L.comp (fderiv ℝ (f : ℝ^3 → ℂ) (line s))) (EuclideanSpace.single j (1 : ℝ))‖
          ≤ ‖L.comp (fderiv ℝ (f : ℝ^3 → ℂ) (line s))‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖L.comp (fderiv ℝ (f : ℝ^3 → ℂ) (line s))‖ := by
            rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ ‖L‖ * ‖fderiv ℝ (f : ℝ^3 → ℂ) (line s)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((20 / 3 : ℝ) * ‖f (line s)‖ ^ (17 / 3 : ℝ)) * ‖fderiv ℝ (f : ℝ^3 → ℂ) (line s)‖ := by
            gcongr
  have hG_int : Integrable (fun s : ℝ => G (line s)) volume :=
    line_integrable_of_schwartz f x₀ j
  have hstep : ∀ R : ℝ, R ≤ t → φ t - φ R ≤ ∫ s : ℝ, G (line s) := by
    intro R hRt
    choose d hd_has hd_le using hφ_deriv
    have hd_int : IntervalIntegrable d volume R t := by
      have hG_ii : IntervalIntegrable (fun s : ℝ => G (line s)) volume R t :=
        hG_int.intervalIntegrable
      have hd_meas : AEStronglyMeasurable d (volume.restrict (uIoc R t)) := by
        have heq : d = deriv φ := funext fun s => (hd_has s).deriv.symm
        rw [heq]
        exact (aestronglyMeasurable_deriv φ _).mono_measure Measure.restrict_le_self
      exact IntervalIntegrable.mono_fun' hG_ii hd_meas (Eventually.of_forall fun s => by
        dsimp only
        rw [Real.norm_eq_abs]
        exact hd_le s)
    have hftc : ∫ s in R..t, d s = φ t - φ R :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd_has s) hd_int
    rw [← hftc, intervalIntegral.integral_of_le hRt]
    have hG_on : IntegrableOn (fun s : ℝ => G (line s)) (Ioc R t) volume := hG_int.integrableOn
    have hd_on : IntegrableOn d (Ioc R t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hRt).mp hd_int
    calc
      ∫ s in Ioc R t, d s ≤ ∫ s in Ioc R t, G (line s) :=
        setIntegral_mono_on hd_on hG_on measurableSet_Ioc fun s _ =>
          (le_abs_self (d s)).trans (hd_le s)
      _ ≤ ∫ s : ℝ, G (line s) :=
        setIntegral_le_integral hG_int (Eventually.of_forall fun s => by dsimp [G]; positivity)
  have htend : Tendsto φ atBot (𝓝 0) := by
    have hnorm_tend : Tendsto (fun s : ℝ => ‖f (line s)‖) atBot (𝓝 0) := by
      obtain ⟨C1, hC1⟩ := f.decay' 1 0
      have hC1_nn : 0 ≤ C1 := le_trans (by positivity) (hC1 0)
      refine squeeze_zero_norm' (a := fun s : ℝ => C1 / (-s - ‖x₀‖)) ?_ ?_
      · filter_upwards [eventually_le_atBot (-(‖x₀‖ + 1))] with s hs
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hpos : 0 < -s - ‖x₀‖ := by linarith
        have hge : -s - ‖x₀‖ ≤ ‖line s‖ := by
          have h1 : ‖s • EuclideanSpace.single j (1 : ℝ)‖ = |s| := by
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
          have h2 : ‖line s - x₀‖ ≤ ‖line s‖ + ‖x₀‖ := norm_sub_le (line s) x₀
          have h3 : line s - x₀ = s • EuclideanSpace.single j (1 : ℝ) := by dsimp [line]; abel
          rw [h3, h1, abs_of_neg (by linarith [norm_nonneg x₀])] at h2
          linarith
        have hmul := hC1 (line s)
        simp only [pow_one, norm_iteratedFDeriv_zero] at hmul
        rw [le_div_iff₀ hpos]
        calc
          ‖f (line s)‖ * (-s - ‖x₀‖) ≤ ‖f (line s)‖ * ‖line s‖ :=
            mul_le_mul_of_nonneg_left hge (norm_nonneg _)
          _ = ‖line s‖ * ‖f (line s)‖ := mul_comm _ _
          _ ≤ C1 := hmul
      · have h1 : Tendsto (fun s : ℝ => -s - ‖x₀‖) atBot atTop :=
          (tendsto_neg_atBot_atTop).atTop_add tendsto_const_nhds
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp h1).const_mul C1
    have hcont : ContinuousAt (fun u : ℝ => u ^ (20 / 3 : ℝ)) 0 :=
      (continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).continuousAt
    have h0 : (0 : ℝ) ^ (20 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [← h0]
    exact hcont.tendsto.comp hnorm_tend
  have hsub_tend : Tendsto (fun R : ℝ => φ t - φ R) atBot (𝓝 (φ t)) := by
    simpa using tendsto_const_nhds.sub htend
  exact le_of_tendsto hsub_tend (eventually_le_atBot t |>.mono hstep)

private lemma loomis_whitney_3d {g H : ℝ × (ℝ × ℝ) → ℝ}
    (hg_int : Integrable g ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))))
    (hH_int : Integrable H ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))))
    (hH_nn : ∀ p, 0 ≤ H p)
    (hbound : ∀ a b c : ℝ,
      g (a, (b, c)) ≤
        (∫ s : ℝ, H (s, (b, c))) ^ (1 / 2 : ℝ) *
        (∫ s : ℝ, H (a, (s, c))) ^ (1 / 2 : ℝ) *
        (∫ s : ℝ, H (a, (b, s))) ^ (1 / 2 : ℝ)) :
    ∫ p, g p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) ≤
      (∫ p, H p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))) ^ (3 / 2 : ℝ) := by
  let μ1 : Measure ℝ := volume
  let μ2 : Measure (ℝ × ℝ) := μ1.prod μ1
  let μ3 : Measure (ℝ × (ℝ × ℝ)) := μ1.prod μ2
  set J : ℝ := ∫ p, H p ∂μ3
  have hJ_nn : 0 ≤ J := integral_nonneg hH_nn
  let F0 : ℝ × ℝ → ℝ := fun bc => ∫ a : ℝ, H (a, bc)
  let F1 : ℝ × ℝ → ℝ := fun ac => ∫ b : ℝ, H (ac.1, (b, ac.2))
  let F2 : ℝ × ℝ → ℝ := fun ab => ∫ c : ℝ, H (ab.1, (ab.2, c))
  have hF0_nn : ∀ p, 0 ≤ F0 p := fun p => integral_nonneg fun a => hH_nn (a, p)
  have hF1_nn : ∀ p, 0 ≤ F1 p := fun p => integral_nonneg fun b => hH_nn (p.1, (b, p.2))
  have hF2_nn : ∀ p, 0 ≤ F2 p := fun p => integral_nonneg fun c => hH_nn (p.1, (p.2, c))
  -- Measure-preserving coordinate permutations on R x (R x R)
  let rot1 : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.prodAssoc).symm.trans
      (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl ℝ)).trans
        (MeasurableEquiv.prodAssoc))
  let rot2 : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.prodComm).trans (MeasurableEquiv.prodAssoc)
  let rev3 : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.prodComm).trans
      (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl ℝ)).trans
        (MeasurableEquiv.prodAssoc))
  have hmp_rot1 : MeasurePreserving rot1 μ3 μ3 := by
    have hA := MeasureTheory.measurePreserving_prodAssoc μ1 μ1 μ1
    have hS := (Measure.measurePreserving_swap (μ := μ1) (ν := μ1)).prod (MeasurePreserving.id μ1)
    exact (hA.comp hS).comp hA.symm
  have hmp_rot2 : MeasurePreserving rot2 μ3 μ3 := by
    have hA := MeasureTheory.measurePreserving_prodAssoc μ1 μ1 μ1
    have hC := Measure.measurePreserving_swap (μ := μ1) (ν := μ2)
    exact hA.comp hC
  have hmp_rev3 : MeasurePreserving rev3 μ3 μ3 := by
    have hA := MeasureTheory.measurePreserving_prodAssoc μ1 μ1 μ1
    have hC := Measure.measurePreserving_swap (μ := μ1) (ν := μ2)
    have hS1 := (Measure.measurePreserving_swap (μ := μ1) (ν := μ1)).prod (MeasurePreserving.id μ1)
    exact (hA.comp hS1).comp hC
  have hF0_int : Integrable F0 μ2 := hH_int.integral_prod_right
  have hF0_val : ∫ p, F0 p ∂μ2 = J := (integral_prod_symm H hH_int).symm
  have hH1_int : Integrable (fun p => H (rot1 p)) μ3 :=
    hmp_rot1.integrable_comp_emb rot1.measurableEmbedding |>.mpr hH_int
  have hF1_int : Integrable F1 μ2 := hH1_int.integral_prod_right
  have hF1_val : ∫ p, F1 p ∂μ2 = J := by
    have h1 : ∫ p, F1 p ∂μ2 = ∫ p, H (rot1 p) ∂μ3 := (integral_prod_symm (fun p => H (rot1 p)) hH1_int).symm
    have h2 : ∫ p, H (rot1 p) ∂μ3 = J := hmp_rot1.integral_comp' H
    exact h1.trans h2
  have hH2_int : Integrable (fun p => H (rot2 p)) μ3 :=
    hmp_rot2.integrable_comp_emb rot2.measurableEmbedding |>.mpr hH_int
  have hF2_int : Integrable F2 μ2 := hH2_int.integral_prod_right
  have hF2_val : ∫ p, F2 p ∂μ2 = J := by
    have h1 : ∫ p, F2 p ∂μ2 = ∫ p, H (rot2 p) ∂μ3 := (integral_prod_symm (fun p => H (rot2 p)) hH2_int).symm
    have h2 : ∫ p, H (rot2 p) ∂μ3 = J := hmp_rot2.integral_comp' H
    exact h1.trans h2
  -- Marginals of F0, F1, F2
  let M0 : ℝ → ℝ := fun c => ∫ b : ℝ, F0 (b, c)
  let M1 : ℝ → ℝ := fun c => ∫ a : ℝ, F1 (a, c)
  let M2 : ℝ → ℝ := fun b => ∫ a : ℝ, F2 (a, b)
  have hM0_nn : ∀ c, 0 ≤ M0 c := fun c => integral_nonneg fun b => hF0_nn (b, c)
  have hM1_nn : ∀ c, 0 ≤ M1 c := fun c => integral_nonneg fun a => hF1_nn (a, c)
  have hM2_nn : ∀ b, 0 ≤ M2 b := fun b => integral_nonneg fun a => hF2_nn (a, b)
  have hM0_int : Integrable M0 μ1 := hF0_int.integral_prod_right
  have hM1_int : Integrable M1 μ1 := hF1_int.integral_prod_right
  have hM2_int : Integrable M2 μ1 := hF2_int.integral_prod_right
  have hM0_val : ∫ c, M0 c ∂μ1 = J := (integral_prod_symm F0 hF0_int).symm.trans hF0_val
  have hM1_val : ∫ c, M1 c ∂μ1 = J := (integral_prod_symm F1 hF1_int).symm.trans hF1_val
  have hM2_val : ∫ b, M2 b ∂μ1 = J := (integral_prod_symm F2 hF2_int).symm.trans hF2_val
  -- Rewrite ∫ g as ∫ c, ∫ b, ∫ a, g (a, (b, c))
  have hg_rev_int : Integrable (fun p => g (rev3 p)) μ3 :=
    hmp_rev3.integrable_comp_emb rev3.measurableEmbedding |>.mpr hg_int
  have hg_eq : ∫ p, g p ∂μ3 = ∫ c : ℝ, ∫ b : ℝ, ∫ a : ℝ, g (a, (b, c)) ∂μ1 ∂μ1 ∂μ1 := by
    rw [← hmp_rev3.integral_comp' g, integral_prod _ hg_rev_int]
    refine integral_congr_ae ?_
    filter_upwards [hg_rev_int.prod_right_ae] with c hc
    exact integral_prod _ hc
  have houter_int : Integrable (fun c : ℝ => ∫ b : ℝ, ∫ a : ℝ, g (a, (b, c)) ∂μ1 ∂μ1) μ1 := by
    have h1 := hg_rev_int.integral_prod_left
    refine h1.congr ?_
    filter_upwards [hg_rev_int.prod_right_ae] with c hc
    exact integral_prod _ hc
  have hmid_bound : ∀ᵐ c ∂μ1,
      (∫ b : ℝ, ∫ a : ℝ, g (a, (b, c)) ∂μ1 ∂μ1) ≤
        (M1 c) ^ (1 / 2 : ℝ) * (M0 c) ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) := by
    filter_upwards [hg_rev_int.prod_right_ae, hF0_int.prod_left_ae, hF1_int.prod_left_ae]
      with c hc_g hc_F0 hc_F1
    have hinner_int : Integrable (fun b : ℝ => ∫ a : ℝ, g (a, (b, c)) ∂μ1) μ1 :=
      hc_g.integral_prod_left
    have hinner_bound : ∀ᵐ b ∂μ1,
        (∫ a : ℝ, g (a, (b, c)) ∂μ1) ≤
          (M1 c) ^ (1 / 2 : ℝ) * ((F0 (b, c)) ^ (1 / 2 : ℝ) * (M2 b) ^ (1 / 2 : ℝ)) := by
      filter_upwards [hc_g.prod_right_ae, hF2_int.prod_left_ae] with b hb_g hb_F2
      have hcs1 := integral_sqrt_mul_sqrt_le
        (fun a => hF1_nn (a, c)) (fun a => hF2_nn (a, b)) hc_F1 hb_F2
      have hprod_a : Integrable (fun a : ℝ =>
          (F0 (b, c)) ^ (1 / 2 : ℝ) * ((F1 (a, c)) ^ (1 / 2 : ℝ) * (F2 (a, b)) ^ (1 / 2 : ℝ))) μ1 := by
        have hdom : Integrable (fun a : ℝ => (1 / 2 : ℝ) * F1 (a, c) + (1 / 2 : ℝ) * F2 (a, b)) μ1 :=
          (hc_F1.const_mul _).add (hb_F2.const_mul _)
        have hmeas : AEStronglyMeasurable
            (fun a : ℝ => (F1 (a, c)) ^ (1 / 2 : ℝ) * (F2 (a, b)) ^ (1 / 2 : ℝ)) μ1 :=
          ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
            hc_F1.aestronglyMeasurable).mul
          ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
            hb_F2.aestronglyMeasurable)
        have h1 : Integrable (fun a : ℝ => (F1 (a, c)) ^ (1 / 2 : ℝ) * (F2 (a, b)) ^ (1 / 2 : ℝ)) μ1 := by
          refine hdom.mono' hmeas (Eventually.of_forall fun a => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hF1_nn (a, c)) _) (Real.rpow_nonneg (hF2_nn (a, b)) _))]
          exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
            (hF1_nn (a, c)) (hF2_nn (a, b)) (by norm_num)
        exact h1.const_mul _
      have hmono1 : (∫ a : ℝ, g (a, (b, c)) ∂μ1) ≤
          (F0 (b, c)) ^ (1 / 2 : ℝ) * ∫ a : ℝ, (F1 (a, c)) ^ (1 / 2 : ℝ) * (F2 (a, b)) ^ (1 / 2 : ℝ) ∂μ1 := by
        rw [← integral_const_mul]
        refine integral_mono hb_g hprod_a fun a => ?_
        simpa [F0, F1, F2, mul_assoc] using hbound a b c
      calc
        (∫ a : ℝ, g (a, (b, c)) ∂μ1)
            ≤ (F0 (b, c)) ^ (1 / 2 : ℝ) * ((M1 c) ^ (1 / 2 : ℝ) * (M2 b) ^ (1 / 2 : ℝ)) :=
              hmono1.trans (mul_le_mul_of_nonneg_left hcs1 (Real.rpow_nonneg (hF0_nn (b, c)) _))
        _ = (M1 c) ^ (1 / 2 : ℝ) * ((F0 (b, c)) ^ (1 / 2 : ℝ) * (M2 b) ^ (1 / 2 : ℝ)) := by ring
    have hprod_b : Integrable (fun b : ℝ =>
        (M1 c) ^ (1 / 2 : ℝ) * ((F0 (b, c)) ^ (1 / 2 : ℝ) * (M2 b) ^ (1 / 2 : ℝ))) μ1 := by
      have hdom : Integrable (fun b : ℝ => (1 / 2 : ℝ) * F0 (b, c) + (1 / 2 : ℝ) * M2 b) μ1 :=
        (hc_F0.const_mul _).add (hM2_int.const_mul _)
      have hmeas : AEStronglyMeasurable
          (fun b : ℝ => (F0 (b, c)) ^ (1 / 2 : ℝ) * (M2 b) ^ (1 / 2 : ℝ)) μ1 :=
        ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
          hc_F0.aestronglyMeasurable).mul
        ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
          hM2_int.aestronglyMeasurable)
      have h1 : Integrable (fun b : ℝ => (F0 (b, c)) ^ (1 / 2 : ℝ) * (M2 b) ^ (1 / 2 : ℝ)) μ1 := by
        refine hdom.mono' hmeas (Eventually.of_forall fun b => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hF0_nn (b, c)) _) (Real.rpow_nonneg (hM2_nn b) _))]
        exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
          (hF0_nn (b, c)) (hM2_nn b) (by norm_num)
      exact h1.const_mul _
    have hmono2 : (∫ b : ℝ, ∫ a : ℝ, g (a, (b, c)) ∂μ1 ∂μ1) ≤
        (M1 c) ^ (1 / 2 : ℝ) * ∫ b : ℝ, (F0 (b, c)) ^ (1 / 2 : ℝ) * (M2 b) ^ (1 / 2 : ℝ) ∂μ1 := by
      rw [← integral_const_mul]
      exact integral_mono_ae hinner_int hprod_b hinner_bound
    have hcs2 := integral_sqrt_mul_sqrt_le
      (fun b => hF0_nn (b, c)) hM2_nn hc_F0 hM2_int
    rw [hM2_val] at hcs2
    calc
      (∫ b : ℝ, ∫ a : ℝ, g (a, (b, c)) ∂μ1 ∂μ1)
          ≤ (M1 c) ^ (1 / 2 : ℝ) * ((M0 c) ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ)) :=
            hmono2.trans (mul_le_mul_of_nonneg_left hcs2 (Real.rpow_nonneg (hM1_nn c) _))
      _ = (M1 c) ^ (1 / 2 : ℝ) * (M0 c) ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) := by ring
  have hprod_c : Integrable (fun c : ℝ =>
      (M1 c) ^ (1 / 2 : ℝ) * (M0 c) ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ)) μ1 := by
    have hdom : Integrable (fun c : ℝ => (1 / 2 : ℝ) * M1 c + (1 / 2 : ℝ) * M0 c) μ1 :=
      (hM1_int.const_mul _).add (hM0_int.const_mul _)
    have hmeas : AEStronglyMeasurable
        (fun c : ℝ => (M1 c) ^ (1 / 2 : ℝ) * (M0 c) ^ (1 / 2 : ℝ)) μ1 :=
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        hM1_int.aestronglyMeasurable).mul
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        hM0_int.aestronglyMeasurable)
    have h1 : Integrable (fun c : ℝ => (M1 c) ^ (1 / 2 : ℝ) * (M0 c) ^ (1 / 2 : ℝ)) μ1 := by
      refine hdom.mono' hmeas (Eventually.of_forall fun c => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hM1_nn c) _) (Real.rpow_nonneg (hM0_nn c) _))]
      exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
        (hM1_nn c) (hM0_nn c) (by norm_num)
    exact h1.mul_const _
  have hmono3 : (∫ c : ℝ, ∫ b : ℝ, ∫ a : ℝ, g (a, (b, c)) ∂μ1 ∂μ1 ∂μ1) ≤
      (∫ c : ℝ, (M1 c) ^ (1 / 2 : ℝ) * (M0 c) ^ (1 / 2 : ℝ) ∂μ1) * J ^ (1 / 2 : ℝ) := by
    rw [← integral_mul_const]
    exact integral_mono_ae houter_int hprod_c hmid_bound
  have hcs3 := integral_sqrt_mul_sqrt_le hM1_nn hM0_nn hM1_int hM0_int
  rw [hM1_val, hM0_val] at hcs3
  rw [hg_eq]
  calc
    (∫ c : ℝ, ∫ b : ℝ, ∫ a : ℝ, g (a, (b, c)) ∂μ1 ∂μ1 ∂μ1)
        ≤ (J ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ)) * J ^ (1 / 2 : ℝ) :=
          hmono3.trans (mul_le_mul_of_nonneg_right hcs3 (Real.rpow_nonneg hJ_nn _))
    _ = J ^ (3 / 2 : ℝ) := by
          by_cases hJ0 : J = 0
          · simp [hJ0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
          · have hJpos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hJ0)
            rw [← Real.rpow_add hJpos, ← Real.rpow_add hJpos]
            norm_num

lemma sobolev_3d_schwartz (f : SchwartzMap (ℝ^3) ℂ) :
    ∫ x : ℝ^3, ‖f x‖ ^ (10 : ℕ) ≤
      ((20 / 3 : ℝ) ^ (10 : ℕ)) *
        (∫ x : ℝ^3, ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 3 : ℝ) := by
  let G : ℝ^3 → ℝ := fun x => (20 / 3 : ℝ) * ‖f x‖ ^ (17 / 3 : ℝ) * ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖
  have hf10_int : Integrable (fun x : ℝ^3 => ‖f x‖ ^ (10 : ℕ)) volume := by
    have h := schwartz_norm_rpow_integrable f (by norm_num : (1 : ℝ) ≤ 10)
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hdf_int : Integrable (fun x : ℝ^3 => ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)) volume := by
    have h := schwartz_norm_rpow_integrable (SchwartzMap.fderivCLM ℝ (ℝ^3) ℂ f)
      (by norm_num : (1 : ℝ) ≤ 30 / 13)
    exact h
  have hprod_eq : ∀ x : ℝ^3,
      ‖f x‖ ^ (17 / 3 : ℝ) * ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ =
        (‖f x‖ ^ (10 : ℕ)) ^ (17 / 30 : ℝ) *
          (‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ) := by
    intro x
    have h1 : (‖f x‖ ^ (10 : ℕ)) ^ (17 / 30 : ℝ) = ‖f x‖ ^ (17 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ‖f x‖ 10, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have h2 : (‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ) =
        ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ := by
      rw [← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [h1, h2]
  have hprod_int : Integrable (fun x : ℝ^3 =>
      (‖f x‖ ^ (10 : ℕ)) ^ (17 / 30 : ℝ) *
        (‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) volume := by
    have hdom : Integrable (fun x : ℝ^3 =>
        (17 / 30 : ℝ) * ‖f x‖ ^ (10 : ℕ) +
          (13 / 30 : ℝ) * ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)) volume :=
      (hf10_int.const_mul _).add (hdf_int.const_mul _)
    have hmeas : AEStronglyMeasurable (fun x : ℝ^3 =>
        (‖f x‖ ^ (10 : ℕ)) ^ (17 / 30 : ℝ) *
          (‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) volume :=
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        hf10_int.aestronglyMeasurable).mul
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        hdf_int.aestronglyMeasurable)
    refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
      (by positivity) (by positivity) (by norm_num)
  have hG_int : Integrable G volume := by
    have h := hprod_int.const_mul (20 / 3 : ℝ)
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp [G]
    rw [← hprod_eq x, mul_assoc]
  -- Transfer via e3 to R x (R x R) and apply 3D Loomis-Whitney
  let g3 : ℝ × (ℝ × ℝ) → ℝ := fun p => ‖f (e3.symm p)‖ ^ (10 : ℕ)
  let H3 : ℝ × (ℝ × ℝ) → ℝ := fun p => G (e3.symm p)
  have hg3_int : Integrable g3 ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (measurePreserving_e3.symm.integrable_comp_emb e3.symm.measurableEmbedding).mpr hf10_int
  have hH3_int : Integrable H3 ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (measurePreserving_e3.symm.integrable_comp_emb e3.symm.measurableEmbedding).mpr hG_int
  have hpt3 : ∀ a b c : ℝ,
      g3 (a, (b, c)) ≤
        (∫ s : ℝ, H3 (s, (b, c))) ^ (1 / 2 : ℝ) *
        (∫ s : ℝ, H3 (a, (s, c))) ^ (1 / 2 : ℝ) *
        (∫ s : ℝ, H3 (a, (b, s))) ^ (1 / 2 : ℝ) := by
    intro a b c
    have hb0 : ‖f (e3.symm (a, (b, c)))‖ ^ (20 / 3 : ℝ) ≤ ∫ s : ℝ, H3 (s, (b, c)) := by
      have h := line_bound_of_schwartz f (e3.symm (0, (b, c))) 0 a
      simpa only [← e3_symm_eq_add_smul_0, H3, G] using h
    have hb1 : ‖f (e3.symm (a, (b, c)))‖ ^ (20 / 3 : ℝ) ≤ ∫ s : ℝ, H3 (a, (s, c)) := by
      have h := line_bound_of_schwartz f (e3.symm (a, (0, c))) 1 b
      simpa only [← e3_symm_eq_add_smul_1, H3, G] using h
    have hb2 : ‖f (e3.symm (a, (b, c)))‖ ^ (20 / 3 : ℝ) ≤ ∫ s : ℝ, H3 (a, (b, s)) := by
      have h := line_bound_of_schwartz f (e3.symm (a, (b, 0))) 2 c
      simpa only [← e3_symm_eq_add_smul_2, H3, G] using h
    set u : ℝ := ‖f (e3.symm (a, (b, c)))‖
    have hu_nn : 0 ≤ u := norm_nonneg _
    have hu20_nn : 0 ≤ u ^ (20 / 3 : ℝ) := Real.rpow_nonneg hu_nn _
    have hr0 := Real.rpow_le_rpow hu20_nn hb0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hr1 := Real.rpow_le_rpow hu20_nn hb1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hr2 := Real.rpow_le_rpow hu20_nn hb2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hmul : ((u ^ (20 / 3 : ℝ)) ^ (1 / 2 : ℝ)) *
        ((u ^ (20 / 3 : ℝ)) ^ (1 / 2 : ℝ)) *
        ((u ^ (20 / 3 : ℝ)) ^ (1 / 2 : ℝ)) = g3 (a, (b, c)) := by
      dsimp [g3]
      change ((u ^ (20 / 3 : ℝ)) ^ (1 / 2 : ℝ)) * ((u ^ (20 / 3 : ℝ)) ^ (1 / 2 : ℝ)) *
        ((u ^ (20 / 3 : ℝ)) ^ (1 / 2 : ℝ)) = u ^ (10 : ℕ)
      by_cases h0 : u = 0
      · simp [h0, Real.zero_rpow (by norm_num : (20 / 3 : ℝ) ≠ 0)]
      · have hpos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm h0)
        rw [← Real.rpow_mul hu_nn, ← Real.rpow_add hpos, ← Real.rpow_add hpos,
          ← Real.rpow_natCast u 10]
        norm_num
    rw [← hmul]
    have h12_nn : 0 ≤ (u ^ (20 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hu20_nn _
    have hI0_nn : 0 ≤ (∫ s : ℝ, H3 (s, (b, c))) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun s => by dsimp [H3, G]; positivity) _
    have hI1_nn : 0 ≤ (∫ s : ℝ, H3 (a, (s, c))) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun s => by dsimp [H3, G]; positivity) _
    exact mul_le_mul (mul_le_mul hr0 hr1 h12_nn hI0_nn) hr2 h12_nn (mul_nonneg hI0_nn hI1_nn)
  have hlw := loomis_whitney_3d hg3_int hH3_int (fun p => by dsimp [H3, G]; positivity) hpt3
  have hg_tr : ∫ p, g3 p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      ∫ x : ℝ^3, ‖f x‖ ^ (10 : ℕ) :=
    measurePreserving_e3.symm.integral_comp' (fun x : ℝ^3 => ‖f x‖ ^ (10 : ℕ))
  have hH_tr : ∫ p, H3 p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      ∫ x : ℝ^3, G x :=
    measurePreserving_e3.symm.integral_comp' G
  rw [hg_tr, hH_tr] at hlw
  -- Apply Holder to ∫ G
  have hG_holder : ∫ x : ℝ^3, G x ≤
      (20 / 3 : ℝ) *
        ((∫ x : ℝ^3, ‖f x‖ ^ (10 : ℕ)) ^ (17 / 30 : ℝ) *
          (∫ x : ℝ^3, ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) := by
    have hG_eq : ∫ x : ℝ^3, G x = (20 / 3 : ℝ) * ∫ x : ℝ^3,
        (‖f x‖ ^ (10 : ℕ)) ^ (17 / 30 : ℝ) *
          (‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [G]
      rw [← hprod_eq x, mul_assoc]
    rw [hG_eq]
    have hh := integral_rpow_mul_rpow_le (θ := (17 / 30 : ℝ)) (by norm_num) (by norm_num)
      (fun _ => by positivity) (fun _ => by positivity) hf10_int hdf_int
      (by rw [show (1 : ℝ) - 17 / 30 = 13 / 30 by norm_num]; exact hprod_int)
    rw [show (1 : ℝ) - 17 / 30 = 13 / 30 by norm_num] at hh
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  set I : ℝ := ∫ x : ℝ^3, ‖f x‖ ^ (10 : ℕ)
  set K : ℝ := ∫ x : ℝ^3, ‖fderiv ℝ (f : ℝ^3 → ℂ) x‖ ^ (30 / 13 : ℝ)
  have hI_nn : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hK_nn : 0 ≤ K := integral_nonneg fun _ => by positivity
  by_cases hI0 : I = 0
  · rw [hI0]
    positivity
  · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    have hstep1 : I ≤ ((20 / 3 : ℝ) * (I ^ (17 / 30 : ℝ) * K ^ (13 / 30 : ℝ))) ^ (3 / 2 : ℝ) :=
      hlw.trans (Real.rpow_le_rpow (integral_nonneg fun _ => by dsimp [G]; positivity) hG_holder
        (by norm_num : (0 : ℝ) ≤ 3 / 2))
    rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hI_nn, ← Real.rpow_mul hK_nn] at hstep1
    have hI_split : I = I ^ (3 / 20 : ℝ) * I ^ ((17 / 30 : ℝ) * (3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hI_pos]
      norm_num
    have hI_cancel : I ^ (3 / 20 : ℝ) ≤
        (20 / 3 : ℝ) ^ (3 / 2 : ℝ) * K ^ ((13 / 30 : ℝ) * (3 / 2 : ℝ)) := by
      have hpos : 0 < I ^ ((17 / 30 : ℝ) * (3 / 2 : ℝ)) := Real.rpow_pos_of_pos hI_pos _
      apply le_of_mul_le_mul_right _ hpos
      calc
        I ^ (3 / 20 : ℝ) * I ^ ((17 / 30 : ℝ) * (3 / 2 : ℝ)) = I := hI_split.symm
        _ ≤ (20 / 3 : ℝ) ^ (3 / 2 : ℝ) *
              (I ^ ((17 / 30 : ℝ) * (3 / 2 : ℝ)) * K ^ ((13 / 30 : ℝ) * (3 / 2 : ℝ))) := hstep1
        _ = ((20 / 3 : ℝ) ^ (3 / 2 : ℝ) * K ^ ((13 / 30 : ℝ) * (3 / 2 : ℝ))) *
              I ^ ((17 / 30 : ℝ) * (3 / 2 : ℝ)) := by ring
    have hraise := Real.rpow_le_rpow (by positivity) hI_cancel (by norm_num : (0 : ℝ) ≤ 20 / 3)
    rw [← Real.rpow_mul hI_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20 / 3), ← Real.rpow_mul hK_nn] at hraise
    have h1 : (3 / 20 : ℝ) * (20 / 3 : ℝ) = 1 := by norm_num
    have h2 : (3 / 2 : ℝ) * (20 / 3 : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
    have h3 : (13 / 30 : ℝ) * (3 / 2 : ℝ) * (20 / 3 : ℝ) = 13 / 3 := by norm_num
    rw [h1, Real.rpow_one, h2, Real.rpow_natCast, h3] at hraise
    exact hraise

end OMA.Proof_NLSCritical_R1_H1_R1_H1

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H1_R1.H1 := by
  open Set MeasureTheory EuclideanGeometry in
  refine ⟨20 / 3, by norm_num, ?_⟩
  intro l hl s
  dsimp only
  intro r hr hgrad_int
  have hsub : Icc (-r) r ⊆ Icc (-l) l := Icc_subset_Icc (by linarith [hr.2]) hr.2
  have ha_int : IntegrableOn (fun t : ℝ => ∫ x : ℝ^3, ‖s.u t x‖ ^ 10) (Icc (-r) r) :=
    s.L10_loc.mono_set hsub
  have hpt_t : ∀ t ∈ Icc (-r) r,
      (∫ x : ℝ^3, ‖s.u t x‖ ^ 10) ≤
        ((20 / 3 : ℝ) ^ (10 : ℕ)) *
          (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 3 : ℝ) := by
    intro t ht
    obtain ⟨f, hf_eq⟩ := s.schwartz t (hsub ht)
    rw [hf_eq]
    exact OMA.Proof_NLSCritical_R1_H1_R1_H1.sobolev_3d_schwartz f
  have hint_le : NLSCritical.L10_local r s.u ≤
      ((20 / 3 : ℝ) ^ (10 : ℕ)) *
        ∫ t in Icc (-r) r, (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 3 : ℝ) := by
    unfold NLSCritical.L10_local
    rw [← integral_const_mul]
    exact setIntegral_mono_on ha_int (hgrad_int.const_mul _) measurableSet_Icc hpt_t
  have hL10_nn : 0 ≤ NLSCritical.L10_local r s.u :=
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have hG_nn : 0 ≤ ∫ t in Icc (-r) r,
      (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 3 : ℝ) :=
    integral_nonneg fun _ => Real.rpow_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hpow := Real.rpow_le_rpow hL10_nn hint_le (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [Real.mul_rpow (by positivity) hG_nn, ← Real.rpow_natCast (20 / 3 : ℝ) 10,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20 / 3)] at hpow
  have h10 : ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 := by norm_num
  rw [h10, Real.rpow_one] at hpow
  have hY1_nn : 0 ≤ (∫ t in Icc (-r) r, ∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 10 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ => integral_nonneg fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _
  calc
    (NLSCritical.L10_local r s.u) ^ (1 / 10 : ℝ)
        ≤ (20 / 3 : ℝ) *
            (∫ t in Icc (-r) r,
              (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 3 : ℝ)) ^ (1 / 10 : ℝ) := hpow
    _ ≤ (20 / 3 : ℝ) *
          ((∫ t in Icc (-r) r, ∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 10 : ℝ) +
            (∫ t in Icc (-r) r,
              (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 3 : ℝ)) ^ (1 / 10 : ℝ)) := by
          gcongr
          linarith

