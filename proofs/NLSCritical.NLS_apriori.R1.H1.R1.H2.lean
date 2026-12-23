import OMAReductions.R_NLSCritical_NLS_apriori_R1_H1_R1
import Mathlib

/-
Proof of `NLSCritical.NLS_apriori.R1.H1.R1.H2`

Establishes the quintic nonlinear gradient estimate and spacetime integrability with explicit
constant `B = 5`:
1. Pointwise Frechet derivative bound: for every differentiable `f : R^3 -> C`,
   `‖fderiv R (fun y => (‖f y‖^4 : C) * f y) x‖ <= 5 * ‖f x‖^4 * ‖fderiv R f x‖`.
2. Spatial Holder inequality with conjugate exponents `7/4` and `7/3` (via Young's inequality)
   using Schwartz decay for `u t` and `fderiv R (u t)`.
3. Spacetime measurability from `ContDiffOn R top` via `fderivWithin` and Tonelli, yielding
   time integrability on `Icc (-r) r` by Young domination.
4. Temporal Holder inequality with exponents `7/4` and `7/3`, raised to power `7/10`.
-/

namespace OMA.Proof_NLSCritical_R1_H1_R1_H2

open Set MeasureTheory EuclideanGeometry
open scoped BigOperators ContDiff

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma hasFDerivAt_quintic (z : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w : ℂ => ((‖w‖ ^ 4 : ℝ) : ℂ) * w) L z ∧
      ‖L‖ ≤ 5 * ‖z‖ ^ 4 := by
  have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h2 := ((hre.pow 2).add (him.pow 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => norm_sq_eq_re_sq_add_im_sq w)
  have h4 := (h2.pow 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring)
  have h4c := Complex.ofRealCLM.hasFDerivAt.comp z h4
  have hmul := h4c.mul (hasFDerivAt_id z)
  refine ⟨_, hmul, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply,
    id_eq, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hcs : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
    have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
      have hz := norm_sq_eq_re_sq_add_im_sq z
      have hw := norm_sq_eq_re_sq_add_im_sq w
      rw [mul_pow, hz, hw]
      nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
    have hnn : 0 ≤ ‖z‖ * ‖w‖ := by positivity
    nlinarith [sq_abs (z.re * w.re + z.im * w.im), abs_nonneg (z.re * w.re + z.im * w.im)]
  have hterm1 : ‖((‖z‖ ^ 4 : ℝ) : ℂ) * w‖ = ‖z‖ ^ 4 * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hterm2 :
      ‖z * ((2 * ‖z‖ ^ 2 * (2 * z.re * w.re + 2 * z.im * w.im) : ℝ) : ℂ)‖ ≤
        4 * ‖z‖ ^ 4 * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have heq : 2 * ‖z‖ ^ 2 * (2 * z.re * w.re + 2 * z.im * w.im) =
        4 * ‖z‖ ^ 2 * (z.re * w.re + z.im * w.im) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ‖z‖ ^ 2)]
    calc
      ‖z‖ * (4 * ‖z‖ ^ 2 * |z.re * w.re + z.im * w.im|)
          ≤ ‖z‖ * (4 * ‖z‖ ^ 2 * (‖z‖ * ‖w‖)) := by gcongr
      _ = 4 * ‖z‖ ^ 4 * ‖w‖ := by ring
  calc
    ‖((‖z‖ ^ 4 : ℝ) : ℂ) * w +
        z * ((2 * ‖z‖ ^ 2 * (2 * z.re * w.re + 2 * z.im * w.im) : ℝ) : ℂ)‖
        ≤ ‖((‖z‖ ^ 4 : ℝ) : ℂ) * w‖ +
          ‖z * ((2 * ‖z‖ ^ 2 * (2 * z.re * w.re + 2 * z.im * w.im) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
    _ ≤ ‖z‖ ^ 4 * ‖w‖ + 4 * ‖z‖ ^ 4 * ‖w‖ := by linarith [hterm1, hterm2]
    _ = 5 * ‖z‖ ^ 4 * ‖w‖ := by ring

private lemma norm_fderiv_quintic_comp_le {f : ℝ^3 → ℂ} {x : ℝ^3}
    (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y : ℝ^3 => ((‖f y‖ ^ 4 : ℝ) : ℂ) * f y) x‖ ≤
      5 * ‖f x‖ ^ 4 * ‖fderiv ℝ f x‖ := by
  obtain ⟨L, hL, hLnorm⟩ := hasFDerivAt_quintic (f x)
  have hcomp : HasFDerivAt (fun y : ℝ^3 => ((‖f y‖ ^ 4 : ℝ) : ℂ) * f y)
      (L.comp (fderiv ℝ f x)) x := hL.comp x hf.hasFDerivAt
  rw [hcomp.fderiv]
  calc
    ‖L.comp (fderiv ℝ f x)‖ ≤ ‖L‖ * ‖fderiv ℝ f x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (5 * ‖f x‖ ^ 4) * ‖fderiv ℝ f x‖ := by gcongr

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
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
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

private lemma contDiffOn_quintic_uncurry {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ^3 => ((‖Function.uncurry s.u p‖ ^ 4 : ℝ) : ℂ) * Function.uncurry s.u p)
      (Icc (-l) l ×ˢ univ) := by
  have hΦ : ContDiff ℝ ∞ (fun z : ℂ => ((‖z‖ ^ 4 : ℝ) : ℂ) * z) := by
    have hsq : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by
      have h : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
        ext z; exact norm_sq_eq_re_sq_add_im_sq z
      rw [h]
      exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
    have h4 : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 4) := by
      have h : (fun z : ℂ => ‖z‖ ^ 4) = fun z : ℂ => (‖z‖ ^ 2) ^ 2 := by ext z; ring
      rw [h]
      exact hsq.pow 2
    exact (Complex.ofRealCLM.contDiff.comp h4).mul contDiff_id
  exact hΦ.comp_contDiffOn s.smooth

private lemma continuousOn_spatial_fderiv_quintic {l : ℝ} (hl : 0 < l)
    (s : NLSCritical.LocalSchwartzSolution l) :
    ContinuousOn
      (fun p : ℝ × ℝ^3 =>
        fderiv ℝ (fun y : ℝ^3 => ((‖s.u p.1 y‖ ^ 4 : ℝ) : ℂ) * s.u p.1 y) p.2)
      (Icc (-l) l ×ˢ univ) := by
  let S : Set (ℝ × ℝ^3) := Icc (-l) l ×ˢ univ
  let G : ℝ × ℝ^3 → ℂ :=
    fun p => ((‖Function.uncurry s.u p‖ ^ 4 : ℝ) : ℂ) * Function.uncurry s.u p
  have hG : ContDiffOn ℝ ∞ G S := contDiffOn_quintic_uncurry s
  have hS_ud : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (by linarith : -l < l)).prod uniqueDiffOn_univ
  have hcont_fw : ContinuousOn (fderivWithin ℝ G S) S :=
    hG.continuousOn_fderivWithin hS_ud (by simp)
  have hcont_comp :
      ContinuousOn (fun p : ℝ × ℝ^3 =>
        (fderivWithin ℝ G S p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^3))) S :=
    (((ContinuousLinearMap.compL ℝ (ℝ^3) (ℝ × ℝ^3) ℂ).flip
      (ContinuousLinearMap.inr ℝ ℝ (ℝ^3))).continuous).comp_continuousOn hcont_fw
  refine hcont_comp.congr fun ⟨t, x⟩ hp => ?_
  have hdiff_p : HasFDerivWithinAt G (fderivWithin ℝ G S (t, x)) S (t, x) :=
    (hG.differentiableOn (by simp) (t, x) hp).hasFDerivWithinAt
  have hinr : HasFDerivAt (fun y : ℝ^3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (ℝ^3)) x :=
    hasFDerivAt_prodMk_right t x
  have hmaps : MapsTo (fun y : ℝ^3 => (t, y)) univ S := fun y _ => ⟨hp.1, trivial⟩
  exact (hasFDerivWithinAt_univ.mp (hdiff_p.comp x hinr.hasFDerivWithinAt hmaps)).fderiv

private lemma aestronglyMeasurable_quintic_spatial_integral {l : ℝ} (hl : 0 < l)
    (s : NLSCritical.LocalSchwartzSolution l) {r : ℝ} (hr : r ∈ Icc 0 l) :
    AEStronglyMeasurable
      (fun t : ℝ => ∫ x : ℝ^3,
        ‖fderiv ℝ (fun y : ℝ^3 => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10 / 7 : ℝ))
      (volume.restrict (Icc (-r) r)) := by
  let S : Set (ℝ × ℝ^3) := Icc (-l) l ×ˢ univ
  let K : Set (ℝ × ℝ^3) := Icc (-r) r ×ˢ univ
  let φ : ℝ × ℝ^3 → ℝ := fun p =>
    ‖fderiv ℝ (fun y : ℝ^3 => ((‖s.u p.1 y‖ ^ 4 : ℝ) : ℂ) * s.u p.1 y) p.2‖ ^ (10 / 7 : ℝ)
  have hsub : K ⊆ S := prod_mono (Icc_subset_Icc (by linarith [hr.2]) hr.2) Subset.rfl
  have hcont : ContinuousOn φ K :=
    ((continuousOn_spatial_fderiv_quintic hl s).mono hsub).norm.rpow_const
      (fun _ _ => Or.inr (by norm_num))
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod MeasurableSet.univ
  have hind_sm : StronglyMeasurable (K.indicator φ) := by
    classical
    refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU => ?_)
    have hpre : K.indicator φ ⁻¹' U = (K ∩ φ ⁻¹' U) ∪ (Kᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
      ext p
      by_cases hp : p ∈ K <;> simp [hp, Set.indicator]
    rw [hpre]
    obtain ⟨V, hVopen, hVeq⟩ := continuousOn_iff'.mp hcont U hU
    have h1 : MeasurableSet (K ∩ φ ⁻¹' U) := by
      rw [show K ∩ φ ⁻¹' U = φ ⁻¹' U ∩ K from inter_comm _ _, hVeq]
      exact hVopen.measurableSet.inter hK_meas
    have h2 : MeasurableSet (Kᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
      split_ifs
      · exact hK_meas.compl.inter MeasurableSet.univ
      · simp
    exact h1.union h2
  have hsm_int : StronglyMeasurable (fun t : ℝ => ∫ x : ℝ^3, K.indicator φ (t, x)) :=
    hind_sm.integral_prod_right'
  refine hsm_int.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact indicator_of_mem (show (t, x) ∈ K from ⟨ht, trivial⟩) φ

private lemma spatial_holder_at_t {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) :
    ∫ x : ℝ^3, ‖fderiv ℝ (fun y : ℝ^3 => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10 / 7 : ℝ) ≤
      (5 : ℝ) ^ (10 / 7 : ℝ) *
        ((∫ x : ℝ^3, ‖s.u t x‖ ^ 10) ^ (4 / 7 : ℝ) *
          (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 7 : ℝ)) := by
  obtain ⟨f, hf_eq⟩ := s.schwartz t ht
  have hf_diff : ∀ x : ℝ^3, DifferentiableAt ℝ (s.u t) x := fun x => by
    rw [hf_eq]
    exact f.differentiableAt
  have hpt : ∀ x : ℝ^3,
      ‖fderiv ℝ (fun y : ℝ^3 => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10 / 7 : ℝ) ≤
        (5 : ℝ) ^ (10 / 7 : ℝ) *
          ((‖s.u t x‖ ^ (10 : ℕ)) ^ (4 / 7 : ℝ) *
            (‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 7 : ℝ)) := by
    intro x
    have h1 := norm_fderiv_quintic_comp_le (hf_diff x)
    have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 10 / 7)
    calc
      ‖fderiv ℝ (fun y : ℝ^3 => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10 / 7 : ℝ)
          ≤ (5 * ‖s.u t x‖ ^ 4 * ‖fderiv ℝ (s.u t) x‖) ^ (10 / 7 : ℝ) := h2
      _ = (5 : ℝ) ^ (10 / 7 : ℝ) * (‖s.u t x‖ ^ 4) ^ (10 / 7 : ℝ) *
            ‖fderiv ℝ (s.u t) x‖ ^ (10 / 7 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _),
              Real.mul_rpow (by norm_num) (by positivity)]
      _ = (5 : ℝ) ^ (10 / 7 : ℝ) *
            ((‖s.u t x‖ ^ (10 : ℕ)) ^ (4 / 7 : ℝ) *
              (‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 7 : ℝ)) := by
            have hpow1 : (‖s.u t x‖ ^ 4) ^ (10 / 7 : ℝ) = (‖s.u t x‖ ^ (10 : ℕ)) ^ (4 / 7 : ℝ) := by
              rw [← Real.rpow_natCast ‖s.u t x‖ 4, ← Real.rpow_natCast ‖s.u t x‖ 10,
                ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
              norm_num
            have hpow2 : ‖fderiv ℝ (s.u t) x‖ ^ (10 / 7 : ℝ) =
                (‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 7 : ℝ) := by
              rw [← Real.rpow_mul (norm_nonneg _)]
              norm_num
            rw [hpow1, hpow2]
            ring
  have ha_int : Integrable (fun x : ℝ^3 => ‖s.u t x‖ ^ (10 : ℕ)) volume := by
    have h := schwartz_norm_rpow_integrable f (by norm_num : (1 : ℝ) ≤ 10)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hf_eq, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hb_int : Integrable (fun x : ℝ^3 => ‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) volume := by
    have h := schwartz_norm_rpow_integrable (SchwartzMap.fderivCLM ℝ (ℝ^3) ℂ f)
      (by norm_num : (1 : ℝ) ≤ 10 / 3)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    rw [hf_eq]
    rfl
  have hprod_int :
      Integrable (fun x : ℝ^3 =>
        (‖s.u t x‖ ^ (10 : ℕ)) ^ (4 / 7 : ℝ) *
          (‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 7 : ℝ)) volume := by
    have hdom : Integrable (fun x : ℝ^3 =>
        (4 / 7 : ℝ) * ‖s.u t x‖ ^ (10 : ℕ) +
          (3 / 7 : ℝ) * ‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) volume :=
      (ha_int.const_mul _).add (hb_int.const_mul _)
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ^3 =>
          (‖s.u t x‖ ^ (10 : ℕ)) ^ (4 / 7 : ℝ) *
            (‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 7 : ℝ)) volume :=
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        ha_int.aestronglyMeasurable).mul
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        hb_int.aestronglyMeasurable)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
      (by positivity) (by positivity) (by norm_num)
  have hlhs_int :
      Integrable (fun x : ℝ^3 =>
        ‖fderiv ℝ (fun y : ℝ^3 => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10 / 7 : ℝ)) volume := by
    have hg_cont : Continuous (fun y : ℝ^3 =>
        fderiv ℝ (fun z : ℝ^3 => ((‖s.u t z‖ ^ 4 : ℝ) : ℂ) * s.u t z) y) := by
      have hf_cd : ContDiff ℝ ∞ (fun z : ℝ^3 => ((‖f z‖ ^ 4 : ℝ) : ℂ) * f z) := by
        have hsq : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by
          have h : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
            ext z; exact norm_sq_eq_re_sq_add_im_sq z
          rw [h]
          exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
        have h4 : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 4) := by
          have h : (fun z : ℂ => ‖z‖ ^ 4) = fun z : ℂ => (‖z‖ ^ 2) ^ 2 := by ext z; ring
          rw [h]
          exact hsq.pow 2
        exact ((Complex.ofRealCLM.contDiff.comp h4).mul contDiff_id).comp (f.smooth ⊤)
      have hcd : ContDiff ℝ ∞ (fun z : ℝ^3 => ((‖s.u t z‖ ^ 4 : ℝ) : ℂ) * s.u t z) := by
        simpa [hf_eq] using hf_cd
      exact hcd.continuous_fderiv (by simp)
    have hmeas : AEStronglyMeasurable (fun x : ℝ^3 =>
        ‖fderiv ℝ (fun y : ℝ^3 => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10 / 7 : ℝ)) volume :=
      (hg_cont.norm.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable
    refine (hprod_int.const_mul ((5 : ℝ) ^ (10 / 7 : ℝ))).mono' hmeas
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  have hmono := integral_mono hlhs_int (hprod_int.const_mul ((5 : ℝ) ^ (10 / 7 : ℝ))) hpt
  rw [integral_const_mul] at hmono
  have hholder := integral_rpow_mul_rpow_le (θ := (4 / 7 : ℝ)) (by norm_num) (by norm_num)
    (fun _ => by positivity) (fun _ => by positivity) ha_int hb_int (by
      simpa [show (1 : ℝ) - 4 / 7 = 3 / 7 by norm_num] using hprod_int)
  rw [show (1 : ℝ) - 4 / 7 = 3 / 7 by norm_num] at hholder
  exact hmono.trans (mul_le_mul_of_nonneg_left hholder (by positivity))

end OMA.Proof_NLSCritical_R1_H1_R1_H2

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H1_R1.H2 := by
  open Set MeasureTheory EuclideanGeometry in
  refine ⟨5, by norm_num, ?_⟩
  intro l hl s
  dsimp only
  intro r hr hgrad_int
  set a : ℝ → ℝ := fun t => ∫ x : ℝ^3, ‖s.u t x‖ ^ 10
  set b : ℝ → ℝ := fun t => ∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10 / 3 : ℝ)
  set h : ℝ → ℝ := fun t => ∫ x : ℝ^3,
    ‖fderiv ℝ (fun y : ℝ^3 => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10 / 7 : ℝ)
  have hsub : Icc (-r) r ⊆ Icc (-l) l := Icc_subset_Icc (by linarith [hr.2]) hr.2
  have ha_int : IntegrableOn a (Icc (-r) r) := s.L10_loc.mono_set hsub
  have ha_nn : ∀ t, 0 ≤ a t := fun t => integral_nonneg fun _ => by positivity
  have hb_nn : ∀ t, 0 ≤ b t := fun t => integral_nonneg fun _ => by positivity
  have hh_nn : ∀ t, 0 ≤ h t := fun t => integral_nonneg fun _ => by positivity
  have hpt_t : ∀ t ∈ Icc (-r) r,
      h t ≤ (5 : ℝ) ^ (10 / 7 : ℝ) * ((a t) ^ (4 / 7 : ℝ) * (b t) ^ (3 / 7 : ℝ)) :=
    fun t ht => OMA.Proof_NLSCritical_R1_H1_R1_H2.spatial_holder_at_t s (hsub ht)
  have hprod_int_t :
      IntegrableOn (fun t => (a t) ^ (4 / 7 : ℝ) * (b t) ^ (3 / 7 : ℝ)) (Icc (-r) r) := by
    have hdom : IntegrableOn (fun t => (4 / 7 : ℝ) * a t + (3 / 7 : ℝ) * b t) (Icc (-r) r) :=
      (ha_int.const_mul _).add (hgrad_int.const_mul _)
    have hmeas : AEStronglyMeasurable
        (fun t => (a t) ^ (4 / 7 : ℝ) * (b t) ^ (3 / 7 : ℝ)) (volume.restrict (Icc (-r) r)) :=
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        ha_int.aestronglyMeasurable).mul
      ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).comp_aestronglyMeasurable
        hgrad_int.aestronglyMeasurable)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
      (ha_nn t) (hb_nn t) (by norm_num)
  have hh_int : IntegrableOn h (Icc (-r) r) := by
    have hmeas := OMA.Proof_NLSCritical_R1_H1_R1_H2.aestronglyMeasurable_quintic_spatial_integral hl s hr
    refine (hprod_int_t.const_mul ((5 : ℝ) ^ (10 / 7 : ℝ))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (hh_nn t)]
    exact hpt_t t ht
  refine ⟨hh_int, ?_⟩
  have hmono_t : ∫ t in Icc (-r) r, h t ≤
      (5 : ℝ) ^ (10 / 7 : ℝ) * ∫ t in Icc (-r) r, (a t) ^ (4 / 7 : ℝ) * (b t) ^ (3 / 7 : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hh_int (hprod_int_t.const_mul _) measurableSet_Icc hpt_t
  have hholder_t := OMA.Proof_NLSCritical_R1_H1_R1_H2.integral_rpow_mul_rpow_le
    (μ := volume.restrict (Icc (-r) r)) (θ := (4 / 7 : ℝ))
    (by norm_num) (by norm_num) ha_nn hb_nn ha_int hgrad_int (by
      rw [show (1 : ℝ) - 4 / 7 = 3 / 7 by norm_num]
      exact hprod_int_t)
  rw [show (1 : ℝ) - 4 / 7 = 3 / 7 by norm_num] at hholder_t
  have hcomb : ∫ t in Icc (-r) r, h t ≤
      (5 : ℝ) ^ (10 / 7 : ℝ) *
        ((∫ t in Icc (-r) r, a t) ^ (4 / 7 : ℝ) *
          (∫ t in Icc (-r) r, b t) ^ (3 / 7 : ℝ)) :=
    hmono_t.trans (mul_le_mul_of_nonneg_left hholder_t (by positivity))
  have hA_nn : 0 ≤ ∫ t in Icc (-r) r, a t := integral_nonneg ha_nn
  have hB_nn : 0 ≤ ∫ t in Icc (-r) r, b t := integral_nonneg hb_nn
  have hH_nn : 0 ≤ ∫ t in Icc (-r) r, h t := integral_nonneg hh_nn
  have hpow := Real.rpow_le_rpow hH_nn hcomb (by norm_num : (0 : ℝ) ≤ 7 / 10)
  have h5 : ((5 : ℝ) ^ (10 / 7 : ℝ)) ^ (7 / 10 : ℝ) = 5 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hA4 : ((∫ t in Icc (-r) r, a t) ^ (4 / 7 : ℝ)) ^ (7 / 10 : ℝ) =
      ((∫ t in Icc (-r) r, a t) ^ (1 / 10 : ℝ)) ^ 4 := by
    rw [← Real.rpow_mul hA_nn, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hA_nn]
    norm_num
  have hB3 : ((∫ t in Icc (-r) r, b t) ^ (3 / 7 : ℝ)) ^ (7 / 10 : ℝ) =
      (∫ t in Icc (-r) r, b t) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_mul hB_nn]
    norm_num
  have hY2_nn : 0 ≤ (∫ t in Icc (-r) r,
      (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 3 : ℝ)) ^ (1 / 10 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _) _
  have hrhs_eq :
      ((5 : ℝ) ^ (10 / 7 : ℝ) *
        ((∫ t in Icc (-r) r, a t) ^ (4 / 7 : ℝ) *
          (∫ t in Icc (-r) r, b t) ^ (3 / 7 : ℝ))) ^ (7 / 10 : ℝ) =
        5 * ((∫ t in Icc (-r) r, a t) ^ (1 / 10 : ℝ)) ^ 4 *
          (∫ t in Icc (-r) r, b t) ^ (3 / 10 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), h5, hA4, hB3, mul_assoc]
  rw [hrhs_eq] at hpow
  change (∫ t in Icc (-r) r, h t) ^ (7 / 10 : ℝ) ≤
    5 * ((∫ t in Icc (-r) r, a t) ^ (1 / 10 : ℝ)) ^ 4 *
      ((∫ t in Icc (-r) r, b t) ^ (3 / 10 : ℝ) +
        (∫ t in Icc (-r) r,
          (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 3 : ℝ)) ^ (1 / 10 : ℝ))
  calc
    (∫ t in Icc (-r) r, h t) ^ (7 / 10 : ℝ)
        ≤ 5 * ((∫ t in Icc (-r) r, a t) ^ (1 / 10 : ℝ)) ^ 4 *
            (∫ t in Icc (-r) r, b t) ^ (3 / 10 : ℝ) := hpow
    _ ≤ 5 * ((∫ t in Icc (-r) r, a t) ^ (1 / 10 : ℝ)) ^ 4 *
          ((∫ t in Icc (-r) r, b t) ^ (3 / 10 : ℝ) +
            (∫ t in Icc (-r) r,
              (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30 / 13 : ℝ)) ^ (13 / 3 : ℝ)) ^ (1 / 10 : ℝ)) := by
          gcongr
          linarith
