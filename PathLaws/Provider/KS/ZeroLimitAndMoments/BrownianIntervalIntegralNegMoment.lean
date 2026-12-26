module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianIntervalIntegral
import PathLaws.Provider.KS.ZeroLimitAndMoments.BrownianIntervalIntegralNegMomentAux
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDriftAemeasurableZero
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_brownianIntervalIntegral (lambda : Ioi (0 : ℝ)) :
    Measurable (fun f : C(ℝ, ℝ) => (brownianIntervalIntegral lambda f).val) := by
  -- Integrate the jointly continuous evaluation formula against restricted Lebesgue measure.
  have h : Continuous (fun p : C(ℝ, ℝ) × ℝ => Real.exp (p.1 p.2 + (lambda : ℝ) * p.2)) := by
    fun_prop
  exact (h.measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (-1 : ℝ) 0))).measurable

private theorem brownianIntervalIntegral_pos (lambda : Ioi (0 : ℝ)) (f : C(ℝ, ℝ)) :
    0 < (brownianIntervalIntegral lambda f).val := by
  -- The unit interval has positive volume and the integrable exponential is positive throughout.
  have : NeZero (volume.restrict (Icc (-1 : ℝ) 0)) := ⟨fun h => by
    have hu := congrArg (fun μ : Measure ℝ => μ univ) h
    simp [Real.volume_Icc] at hu⟩
  exact integral_exp_pos (brownianIntervalIntegral lambda f).property

private theorem brownianIntervalIntegral_negPower_tail
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (D : ℝ) (hB : is_two_sided_brownian_with_drift B P D 0)
    (α : ℝ) (hα : 0 < α) (lambda : Ioi (0 : ℝ)) :
    ∃ T > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ t > T,
      P {ω | t < (brownianIntervalIntegral lambda (B ω)).val ^ (-α)} ≤
        ENNReal.ofReal (K * t ^ (-2 : ℝ)) := by
  let c := brownianIntervalLowerConstant lambda
  have hc : 0 < c := brownianIntervalLowerConstant_pos lambda
  let L := max 1 (4 * D * α)
  let T := (Real.exp L / c) ^ α
  have hbase : 0 < Real.exp L / c := div_pos (Real.exp_pos _) hc
  have hT : 0 < T := Real.rpow_pos_of_pos hbase _
  let A := Real.sqrt (2 / Real.pi) * Real.sqrt D
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨T, hT, A * c ^ (-2 * α), mul_nonneg hA (Real.rpow_nonneg hc.le _), ?_⟩
  intro t ht
  -- At level t for the powered reciprocal, the reciprocal itself is tested at t^(1/α).
  have ht₀ := hT.trans ht
  let x := t ^ α⁻¹
  have hx₀ : 0 < x := Real.rpow_pos_of_pos ht₀ _
  have hxα : x ^ α = t := Real.rpow_inv_rpow ht₀.le hα.ne'
  have hxL : Real.exp L / c < x :=
    (Real.rpow_lt_rpow_iff hbase.le hx₀.le hα).mp (hxα ▸ ht)
  let z := Real.log (c * x)
  have hcx : 0 < c * x := mul_pos hc hx₀
  have hzL : L < z := (Real.lt_log_iff_exp_lt hcx).mpr
    (by simpa only [mul_comm] using (div_lt_iff₀ hc).mp hxL)
  have hz₁ : 1 ≤ z := (le_max_left _ _).trans hzL.le
  have hz₀ : 0 ≤ z := zero_le_one.trans hz₁
  have hcx₁ : 1 < c * x := (Real.log_pos_iff hcx.le).mp (zero_lt_one.trans_le hz₁)
  have hx : c⁻¹ < x := (inv_lt_iff_one_lt_mul₀ hc).mpr (mul_comm c x ▸ hcx₁)
  have hevent : {ω | t < (brownianIntervalIntegral lambda (B ω)).val ^ (-α)} =
      reciprocalIntegralEvent B lambda x := by
    ext ω
    change t < _ ↔ x < (brownianIntervalIntegral lambda (B ω)).val⁻¹
    rw [Real.rpow_neg_eq_inv_rpow, ← hxα]
    exact Real.rpow_lt_rpow_iff hx₀.le
      (inv_pos.mpr (brownianIntervalIntegral_pos lambda (B ω))).le hα
  -- For z above L, the Gaussian exponent is at most -2αz and the factor 1/z is at most one.
  have hrate : -(z ^ 2) / (2 * D) ≤ z * (-2 * α) := by
    apply (div_le_iff₀ (mul_pos two_pos hB.1)).mpr
    have h := mul_le_mul_of_nonneg_right ((le_max_right 1 (4 * D * α)).trans hzL.le) hz₀
    nlinarith only [h]
  have hscale : Real.sqrt (2 / Real.pi) * (Real.sqrt D / z) ≤ A := by
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact div_le_self (Real.sqrt_nonneg _) hz₁
  have hrexp : Real.exp (z * (-2 * α)) = c ^ (-2 * α) * t ^ (-2 : ℝ) := by
    rw [Real.exp_mul, Real.exp_log hcx, Real.mul_rpow hc.le hx₀.le, ← hxα,
      ← Real.rpow_mul hx₀.le]
    rw [mul_comm α (-2)]
  rw [hevent]
  apply (measure_reciprocalIntegralEvent_le P B D hB lambda x hx).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ A * Real.exp (z * (-2 * α)) :=
      mul_le_mul hscale (Real.exp_le_exp.mpr hrate)
        (Real.exp_nonneg _) hA
    _ = _ := by simp only [hrexp, A, mul_assoc]

/-- Lemma A.2 of Dunlap–Sørensen (`lem:R1moments`). The reciprocal of the
tilted Brownian interval integral has every positive moment. The corrected
tail in KS-E36 gives an integrable majorant in the layer-cake formula. -/
theorem brownian_intervalIntegral_negMoment_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (D : ℝ) (hB : is_two_sided_brownian_with_drift B P D 0)
    (α : ℝ) (hα : 0 < α) (lambda : Ioi (0 : ℝ)) :
    Integrable (fun ω => (brownianIntervalIntegral lambda (B ω)).val ^ (-α)) P := by
  let X (ω : Ω) := (brownianIntervalIntegral lambda (B ω)).val ^ (-α)
  -- Joint evaluation and path measurability give measurability of the moment integrand.
  have hm := (is_two_sided_brownian_with_drift_aemeasurable_zero P B D 0 hB).1
  have hI := (measurable_brownianIntervalIntegral lambda).comp_aemeasurable hm
  have hX : AEMeasurable X P := by
    dsimp only [X]
    fun_prop
  have hX₀ : 0 ≤ᵐ[P] X := Eventually.of_forall fun ω =>
    Real.rpow_nonneg (brownianIntervalIntegral_pos lambda (B ω)).le _
  -- Layer cake reduces finiteness to the tail of the powered reciprocal.
  refine ⟨hX.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hX₀).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt P hX₀ hX]
  obtain ⟨T, hT, K, hK, htail⟩ := brownianIntervalIntegral_negPower_tail P B D hB α hα lambda
  -- On (0,T] the tail is at most one, and above T it is bounded by K times t⁻².
  rw [← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  apply ENNReal.add_lt_top.mpr
  constructor
  · calc
      _ ≤ ∫⁻ _ in Ioc 0 T, (1 : ℝ≥0∞) := lintegral_mono fun _ => prob_le_one
      _ < ∞ := by simp [Real.volume_Ioc]
  · have hi : IntegrableOn (fun t : ℝ => K * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
    have hn : 0 ≤ᵐ[volume.restrict (Ioi T)] fun t : ℝ => K * t ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hK (Real.rpow_nonneg (hT.trans ht).le _)
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hasFiniteIntegral_iff_ofReal hn).mp hi.2)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact htail t ht

end PathLaws.KS

end
