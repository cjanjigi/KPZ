module

public import PathLaws.Whittaker.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace PathLaws.Whittaker

noncomputable section

private def q (L u : ℝ) : ℝ :=
  (2 * cosh (u / 2)) ^ (-2 * L)

private lemma two_cosh_pos (u : ℝ) : 0 < 2 * cosh (u / 2) := by positivity

private lemma q_nonneg (L u : ℝ) : 0 ≤ q L u :=
  rpow_nonneg (two_cosh_pos u).le _

private lemma sigmoid_mul_one_sub (u : ℝ) :
    sigmoid u * (1 - sigmoid u) = ((2 * cosh (u / 2)) ^ 2)⁻¹ := by
  have hu : exp u = exp (u / 2) ^ 2 := by
    rw [pow_two, ← exp_add, add_halves]
  rw [← sigmoid_neg, sigmoid_def, sigmoid_def, neg_neg, ← mul_inv]
  congr 1
  rw [cosh_eq, exp_neg, exp_neg, hu]
  field_simp [(exp_pos (u / 2)).ne']
  ring

private lemma beta_jacobian (L u : ℝ) :
    |sigmoid u * (1 - sigmoid u)| •
      (sigmoid u ^ (L - 1) * (1 - sigmoid u) ^ (L - 1)) = q L u := by
  have hs := sigmoid_pos u
  have ht := sub_pos.mpr (sigmoid_lt_one u)
  have hp := mul_pos hs ht
  rw [smul_eq_mul, abs_of_pos hp, ← mul_rpow hs.le ht.le]
  calc
    sigmoid u * (1 - sigmoid u) * (sigmoid u * (1 - sigmoid u)) ^ (L - 1) =
        (sigmoid u * (1 - sigmoid u)) ^ (1 + (L - 1)) := by
          rw [rpow_add hp, rpow_one]
    _ = q L u := by
      rw [show 1 + (L - 1) = L by ring, sigmoid_mul_one_sub, q,
        ← rpow_two, ← rpow_neg (two_cosh_pos u).le, ← rpow_mul (two_cosh_pos u).le]

private lemma real_beta_integral (L : ℝ) (hL : 0 < L) :
    IntegrableOn (fun t : ℝ => t ^ (L - 1) * (1 - t) ^ (L - 1)) (Ioo 0 1) ∧
      (∫ t : ℝ in Ioo 0 1, t ^ (L - 1) * (1 - t) ^ (L - 1)) =
        Gamma L ^ 2 / Gamma (2 * L) := by
  let f : ℝ → ℝ := fun t => t ^ (L - 1) * (1 - t) ^ (L - 1)
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ ((L : ℂ) - 1) * (1 - (t : ℂ)) ^ ((L : ℂ) - 1)
  have hRe : 0 < (L : ℂ).re := by simpa
  -- Compare the two integrands inside the open unit interval.
  have hcast : EqOn g (fun t => (f t : ℂ)) (Ioo 0 1) := by
    intro t ht
    dsimp [g, f]
    rw [show (L : ℂ) - 1 = ((L - 1 : ℝ) : ℂ) by norm_cast,
      show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),
      ← Complex.ofReal_mul]
  have hg : IntegrableOn g (Ioo 0 1) :=
    (Complex.betaIntegral_convergent hRe hRe).1.mono_set Ioo_subset_Ioc_self
  have hf : IntegrableOn f (Ioo 0 1) := by
    have hc := (integrableOn_congr_fun hcast measurableSet_Ioo).mp hg
    have hre := hc.re
    change IntegrableOn (fun t => ((f t : ℝ) : ℂ).re) (Ioo 0 1) at hre
    simpa only [Complex.ofReal_re] using hre
  -- Apply the Gamma product formula and divide by the positive Gamma factor.
  have hBeta : Complex.betaIntegral (L : ℂ) (L : ℂ) = ((∫ t in Ioo 0 1, f t : ℝ) : ℂ) := by
    change (∫ t in (0 : ℝ)..1, g t) = _
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcast, integral_complex_ofReal]
  have hGamma := Complex.Gamma_mul_Gamma_eq_betaIntegral hRe hRe
  rw [hBeta, ← Complex.ofReal_add] at hGamma
  simp only [Complex.Gamma_ofReal, ← Complex.ofReal_mul] at hGamma
  have hProd : Gamma L ^ 2 = Gamma (2 * L) * ∫ t in Ioo 0 1, f t := by
    simpa only [pow_two, two_mul] using Complex.ofReal_injective hGamma
  refine ⟨hf, (eq_div_iff (Gamma_pos_of_pos (by positivity)).ne').2 ?_⟩
  simpa only [mul_comm] using hProd.symm

private lemma q_beta_integral (L : ℝ) (hL : 0 < L) :
    Integrable (q L) ∧ (∫ u, q L u) = Gamma L ^ 2 / Gamma (2 * L) := by
  let f : ℝ → ℝ := fun t => t ^ (L - 1) * (1 - t) ^ (L - 1)
  obtain ⟨hf, hBeta⟩ := real_beta_integral L hL
  -- The change of variables is s = exp(u) / (1 + exp(u)), the real sigmoid.
  have hderiv : ∀ u ∈ (univ : Set ℝ),
      HasDerivWithinAt sigmoid (sigmoid u * (1 - sigmoid u)) univ u :=
    fun u _ => (hasDerivAt_sigmoid u).hasDerivWithinAt
  have hIntegral := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    hderiv sigmoid_injective.injOn f
  have hIntegrable := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    hderiv sigmoid_injective.injOn f
  simp only [image_univ, range_sigmoid, IntegrableOn, Measure.restrict_univ,
    show ∀ u, |sigmoid u * (1 - sigmoid u)| • f (sigmoid u) = q L u from beta_jacobian L]
    at hIntegral hIntegrable
  exact ⟨hIntegrable.mp hf, hIntegral.symm.trans hBeta⟩

private lemma jBeta_eq (L : ℝ) (hL : 0 < L) :
    jBeta L hL = fun u => (Gamma (2 * L) / Gamma L ^ 2) * q L u := by
  funext u
  unfold jBeta q
  rw [show 2 * (L : ℂ) = ((2 * L : ℝ) : ℂ) by norm_cast]
  simp only [Complex.Gamma_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
    rpow_eq_pow]

private lemma jBeta_mass (L : ℝ) (hL : 0 < L) :
    Integrable (jBeta L hL) ∧ (∫ u, jBeta L hL u) = 1 := by
  obtain ⟨hInt, hBeta⟩ := q_beta_integral L hL
  have hG := (Gamma_pos_of_pos hL).ne'
  have hG2 : Gamma (2 * L) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [jBeta_eq]
  refine ⟨hInt.const_mul _, ?_⟩
  rw [integral_const_mul, hBeta]
  field_simp

private lemma jBeta_nonneg (L : ℝ) (hL : 0 < L) (u : ℝ) : 0 ≤ jBeta L hL u := by
  rw [jBeta_eq]
  exact mul_nonneg (div_nonneg (Gamma_pos_of_pos (by positivity)).le (sq_nonneg _))
    (q_nonneg L u)

private lemma integrable_exp_neg_abs : Integrable (fun u : ℝ => exp (-|u|)) := by
  have hleft : IntegrableOn (fun u : ℝ => exp (-|u|)) (Iic 0) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Iic).mp
      (integrableOn_exp_mul_Iic (a := 1) zero_lt_one 0)
    intro u hu
    dsimp
    rw [abs_of_nonpos hu, neg_neg, one_mul]
  have hright : IntegrableOn (fun u : ℝ => exp (-|u|)) (Ioi 0) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp (integrableOn_exp_neg_Ioi 0)
    intro u hu
    dsimp
    rw [abs_of_pos hu]
  simpa only [Iic_union_Ioi, integrableOn_univ] using hleft.union hright

private lemma q_one_le_exp (u : ℝ) : q 1 u ≤ exp (-|u|) := by
  -- The positive exponential term in twice the cosh gives the q₁ majorant.
  have hbase : exp (|u| / 2) ≤ 2 * cosh (u / 2) := by
    rw [← cosh_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), cosh_eq]
    linarith only [exp_pos (-(|u| / 2))]
  calc
    q 1 u ≤ exp (|u| / 2) ^ (-2 : ℝ) := by
      simpa only [q, mul_one] using rpow_le_rpow_of_nonpos (exp_pos _) hbase
        (by norm_num : (-2 : ℝ) ≤ 0)
    _ = exp (-|u|) := by rw [← exp_mul]; congr 1; ring

private lemma integrable_q_one : Integrable (q 1) := by
  have hcont : Continuous (q 1) := by
    unfold q
    exact (continuous_const.mul (continuous_cosh.comp (continuous_id.div_const 2))).rpow_const
      (fun x => Or.inl (two_cosh_pos x).ne')
  refine integrable_exp_neg_abs.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg 1 u)]
  exact q_one_le_exp u

private lemma q_tail_le (L δ u : ℝ) (hL : 1 ≤ L) (hδ : 0 < δ) (hu : δ < |u|) :
    q L u ≤ cosh (δ / 2) ^ (-2 * (L - 1)) * (4 : ℝ) ^ (-(L - 1)) * q 1 u := by
  -- Keep the q₁ factor and use monotonicity of cosh on the remaining power.
  have hc : cosh (δ / 2) ≤ cosh (u / 2) := by
    apply cosh_le_cosh.mpr
    simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ]
    linarith only [hu]
  have hpow := rpow_le_rpow_of_nonpos (two_cosh_pos δ)
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))
    (show -2 * (L - 1) ≤ 0 by linarith only [hL])
  calc
    q L u = (2 * cosh (u / 2)) ^ (-2 * (L - 1)) * q 1 u := by
      unfold q
      rw [← rpow_add (two_cosh_pos u)]
      congr 1
      ring
    _ ≤ (2 * cosh (δ / 2)) ^ (-2 * (L - 1)) * q 1 u :=
      mul_le_mul_of_nonneg_right hpow (q_nonneg 1 u)
    _ = _ := by
      rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (cosh_pos _).le, mul_comm
        ((2 : ℝ) ^ (-2 * (L - 1))), show -2 * (L - 1) = 2 * (-(L - 1)) by ring,
        rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_two]
      norm_num

private lemma q_near_zero_le (L u : ℝ) (hL : 0 < L) (hu : |u| ≤ L ^ (-(1 / 2) : ℝ)) :
    (4 : ℝ) ^ (-L) * exp (-1 / 4) ≤ q L u := by
  have hsq : (L ^ (-(1 / 2) : ℝ)) ^ 2 = L⁻¹ := by
    rw [← rpow_two, ← rpow_mul hL.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, rpow_neg_one]
  have hu2 : u ^ 2 ≤ L⁻¹ := by
    rw [← hsq, ← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hLu : L * u ^ 2 ≤ 1 := by
    calc
      L * u ^ 2 ≤ L * L⁻¹ := mul_le_mul_of_nonneg_left hu2 hL.le
      _ = 1 := mul_inv_cancel₀ hL.ne'
  -- The quadratic bound on cosh controls the density throughout the interval.
  have hc : cosh (u / 2) ≤ exp (u ^ 2 / 8) := by
    convert cosh_le_exp_half_sq (u / 2) using 2
    ring
  calc
    (4 : ℝ) ^ (-L) * exp (-1 / 4) ≤ (4 : ℝ) ^ (-L) * exp (u ^ 2 / 8 * (-2 * L)) := by
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg (by norm_num) _)
      linarith only [hLu]
    _ = (2 * exp (u ^ 2 / 8)) ^ (-2 * L) := by
      rw [exp_mul, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (exp_pos _).le,
        show -2 * L = 2 * (-L) by ring, rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_two]
      norm_num
    _ ≤ q L u := rpow_le_rpow_of_nonpos (two_cosh_pos u)
      (mul_le_mul_of_nonneg_left hc (by norm_num)) (by linarith only [hL])

private lemma q_mass_lower (L : ℝ) (hL : 0 < L) :
    Integrable (q L) ∧
      (2 * L ^ (-(1 / 2) : ℝ)) * (4 : ℝ) ^ (-L) * exp (-1 / 4) ≤ ∫ u, q L u := by
  let r : ℝ := L ^ (-(1 / 2) : ℝ)
  let c : ℝ := (4 : ℝ) ^ (-L) * exp (-1 / 4)
  have hr : 0 < r := rpow_pos_of_pos hL _
  have hInt := (q_beta_integral L hL).1
  -- Integrate the constant lower bound on the interval of radius L^(-1/2).
  have hLower : c * volume.real (Icc (-r) r) ≤ ∫ u in Icc (-r) r, q L u :=
    setIntegral_ge_of_const_le_real measurableSet_Icc (by rw [Real.volume_Icc]; finiteness)
      (fun u hu => q_near_zero_le L u hL (abs_le.mpr hu)) hInt.integrableOn
  have hvol : volume.real (Icc (-r) r) = 2 * r := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hr])]
    ring
  rw [hvol] at hLower
  refine ⟨hInt, ?_⟩
  calc
    (2 * L ^ (-(1 / 2) : ℝ)) * (4 : ℝ) ^ (-L) * exp (-1 / 4) = c * (2 * r) := by
      dsimp [c, r]
      ring
    _ ≤ ∫ u in Icc (-r) r, q L u := hLower
    _ ≤ ∫ u, q L u := setIntegral_le_integral hInt (ae_of_all _ (q_nonneg L))

private lemma jBeta_tail_bound (L : ℝ) (hL : 0 < L) (hL1 : 1 ≤ L)
    (δ : ℝ) (hδ : 0 < δ) :
    Integrable (q 1) ∧ IntegrableOn (jBeta L hL) {u : ℝ | δ < |u|} ∧
      (∫ u in {u : ℝ | δ < |u|}, jBeta L hL u) ≤
        (2 * exp (1 / 4) * (∫ u, q 1 u)) * L ^ (1 / 2 : ℝ) *
          cosh (δ / 2) ^ (-2 * (L - 1)) := by
  let S : Set ℝ := {u : ℝ | δ < |u|}
  let a : ℝ := cosh (δ / 2) ^ (-2 * (L - 1))
  let b : ℝ := (4 : ℝ) ^ (-L)
  let m : ℝ := ∫ u, q 1 u
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hq := q_beta_integral L hL
  have hm : 0 ≤ m := integral_nonneg (q_nonneg 1)
  have ha : 0 < a := rpow_pos_of_pos (cosh_pos _) _
  have hb : 0 < b := rpow_pos_of_pos (by norm_num) _
  have hsplit : (4 : ℝ) ^ (-(L - 1)) = 4 * b := by
    dsimp [b]
    rw [show -(L - 1) = 1 + (-L) by ring, rpow_add (by norm_num : (0 : ℝ) < 4), rpow_one]
  -- Integrate the q₁ majorant on the tail and bound it by its total mass.
  have hmajorant := integrable_q_one.const_mul (a * (4 * b))
  have htail : (∫ u in S, q L u) ≤ a * (4 * b) * m := by
    calc
      (∫ u in S, q L u) ≤ ∫ u in S, (a * (4 * b)) * q 1 u :=
        setIntegral_mono_on hq.1.integrableOn hmajorant.integrableOn hS fun u hu => by
          simpa only [hsplit] using q_tail_le L δ u hL1 hδ hu
      _ ≤ ∫ u, (a * (4 * b)) * q 1 u :=
        setIntegral_le_integral hmajorant
          (ae_of_all _ fun u => mul_nonneg (by positivity) (q_nonneg 1 u))
      _ = _ := integral_const_mul _ _
  -- Express the normalized tail as a quotient of the raw tail by the raw mass.
  have hlo := (q_mass_lower L hL).2
  have hden : 0 < ∫ u, q L u := by
    rw [hq.2]
    exact div_pos (pow_pos (Gamma_pos_of_pos hL) 2) (Gamma_pos_of_pos (by positivity))
  have hnorm : (∫ u in S, jBeta L hL u) = (∫ u in S, q L u) / (∫ u, q L u) := by
    rw [jBeta_eq, integral_const_mul, hq.2, div_eq_mul_inv (∫ u in S, q L u), inv_div, mul_comm]
  have hboundNonneg : 0 ≤ (2 * exp (1 / 4) * m) * L ^ (1 / 2 : ℝ) * a := by positivity
  have hcancel : L ^ (1 / 2 : ℝ) * L ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← rpow_add hL, add_neg_cancel, rpow_zero]
  refine ⟨integrable_q_one, (jBeta_mass L hL).1.integrableOn, ?_⟩
  change (∫ u in S, jBeta L hL u) ≤ _
  rw [hnorm, div_le_iff₀ hden]
  calc
    (∫ u in S, q L u) ≤ a * (4 * b) * m := htail
    _ = ((2 * exp (1 / 4) * m) * L ^ (1 / 2 : ℝ) * a) *
        ((2 * L ^ (-(1 / 2) : ℝ)) * b * exp (-1 / 4)) := by
      have he : exp (1 / 4 : ℝ) * exp (-1 / 4) = 1 := by
        rw [← exp_add, show (1 / 4 : ℝ) + -1 / 4 = 0 by norm_num, exp_zero]
      symm
      calc
        _ = (a * (4 * b) * m) * (L ^ (1 / 2 : ℝ) * L ^ (-(1 / 2) : ℝ)) *
            (exp (1 / 4 : ℝ) * exp (-1 / 4)) := by ring
        _ = _ := by rw [hcancel, he, mul_one, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo hboundNonneg

private lemma tendsto_beta_tail_factor (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun L : ℝ => L ^ (1 / 2 : ℝ) * cosh (δ / 2) ^ (-2 * (L - 1))) atTop (𝓝 0) := by
  let c := cosh (δ / 2)
  have hc : 1 < c := one_lt_cosh.mpr (by positivity)
  have hlog : 0 < log c := log_pos hc
  have hdecay := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (2 * log c)
    (by positivity)
  -- The shifted power of c differs from exp(-(2 log c) L) by a fixed factor.
  have h := hdecay.const_mul (exp (2 * log c))
  rw [mul_zero] at h
  refine h.congr (fun L => ?_)
  change exp (2 * log c) * (L ^ (1 / 2 : ℝ) * exp (-(2 * log c) * L)) =
    L ^ (1 / 2 : ℝ) * c ^ (-2 * (L - 1))
  rw [rpow_def_of_pos (zero_lt_one.trans hc),
    mul_left_comm, ← exp_add]
  congr 2
  ring

/-- Mass and concentration of the beta density in the approximate identity for Astra (J). -/
theorem j_beta_concentration :
    (∀ L hL, Integrable (jBeta L hL) ∧ (∫ u, jBeta L hL u) = 1) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto
      (fun L : {r : ℝ // 0 < r} => ∫ u in {u : ℝ | δ < |u|}, jBeta L L.property u)
      (comap Subtype.val atTop) (𝓝 0) := by
  refine ⟨jBeta_mass, ?_⟩
  intro δ hδ
  -- Squeeze the nonnegative tails along the positive-subtype filter.
  have hval : Tendsto (Subtype.val : {r : ℝ // 0 < r} → ℝ) (comap Subtype.val atTop) atTop :=
    tendsto_comap
  have hdecay := (tendsto_beta_tail_factor δ hδ).const_mul (2 * exp (1 / 4) * (∫ u, q 1 u))
  rw [mul_zero] at hdecay
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hdecay.comp hval)
    (Eventually.of_forall fun L => integral_nonneg (jBeta_nonneg L L.property)) ?_
  filter_upwards [hval.eventually (eventually_ge_atTop 1)] with L hL
  simpa only [Function.comp_apply, mul_assoc] using
    (jBeta_tail_bound L L.property hL δ hδ).2.2

end

end PathLaws.Whittaker
