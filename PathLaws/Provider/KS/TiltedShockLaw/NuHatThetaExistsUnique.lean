module

public import PathLaws.Frozen.KS.TiltedShockLaw.TiltDensity
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import PathLaws.Provider.KS.TiltedShockLaw.Notation
import PathLaws.Provider.KS.TiltedShockLaw.Instances
import PathLaws.Frozen.KS.TiltedShockLaw.AePositiveGapDerivative
import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableSetPositiveGapDerivative
import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableGapDerivative
import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaGapGamma
import PathLaws.Frozen.KS.QueueLaw.NuThetaX0
import PathLaws.Frozen.KS.QueueLaw.NuThetaPushforward
import GreensCDRP.Frozen.Topology.CICMTopologyPolish
import PathLaws.Frozen.KH.StationaryOCYBurke.ReciprocalExponentialFunctionalGammaOfFull
import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianRealIffDriftOneZero
import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianRealAemeasurableAndZero
import PathLaws.Frozen.KH.BrownianTools.ExistsUniqueTwoSidedBrownianWithDriftLaw
import KPZErgodicity.Frozen.Main.StateSpaces.ExpLogHomeomorphisms
import KPZErgodicity.Frozen.Main.BrownianStart.BrownianTiltInitialData
import all PathLaws.Provider.KS.TiltedShockLaw.ContinuousGap
import all PathLaws.Provider.KS.TiltedShockLaw.QueueGapAux

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

private noncomputable def tiltedMeasure (θ : Ioi (0 : ℝ)) : Measure (HeightState × HeightState) :=
  (((nuTheta θ).comap (Subtype.val : positiveGapDerivative → _)).withDensity (tiltDensity θ)).map Subtype.val

private theorem tiltedMeasure_withDensity (θ : Ioi (0 : ℝ)) :
    tiltedMeasure θ = (nuTheta θ).withDensity
      (fun p => ENNReal.ofReal ((1 / (2 * θ.1)) * gapDerivative p.1.1 p.2.1 0)) := by
  have hS := measurableSet_positiveGapDerivative
  have he := MeasurableEmbedding.subtype_coe hS
  -- Transfer the density integral along the inclusion of the full-measure locus.
  ext s hs
  rw [tiltedMeasure, Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs), withDensity_apply _ hs]
  refine (setLIntegral_subtype hS (Subtype.val ⁻¹' s)
    (fun p => ENNReal.ofReal ((1 / (2 * θ.1)) * gapDerivative p.1.1 p.2.1 0))).trans ?_
  rw [image_preimage_eq_inter_range, Subtype.range_coe, ← Measure.restrict_restrict hs,
    Measure.restrict_eq_self_of_ae_mem (ae_positiveGapDerivative θ)]

private theorem gamma_mean_rate_one (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => x) (gammaMeasure a 1) ∧
      (∫ x : ℝ, x ∂gammaMeasure a 1) = a := by
  have ha' : 0 < a + 1 := by positivity
  have hm (b : ℝ) : Measurable (gammaPDF b 1) := (measurable_gammaPDFReal b 1).ennreal_ofReal
  -- Multiplication by x raises the shape by one, with coefficient a.
  have he : (fun x : ℝ => (gammaPDF a 1 x).toReal • x) =ᵐ[volume]
      fun x => a * gammaPDFReal (a + 1) 1 x := by
    have hzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hzero] with x hx
    rw [smul_eq_mul, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha zero_lt_one x)]
    rcases lt_or_gt_of_ne hx with hx | hx
    · simp only [gammaPDFReal, ite_eq_right (not_le.mpr hx), zero_mul, mul_zero]
    · simp only [gammaPDFReal, ite_eq_left hx.le, Real.one_rpow, one_mul, add_sub_cancel_right]
      have hp : x ^ a = x ^ (a - 1) * x := by
        simpa only [sub_add_cancel] using Real.rpow_add_one hx.ne' (a - 1)
      rw [Real.Gamma_add_one ha.ne', hp]
      field_simp [(Real.Gamma_pos_of_pos ha).ne', ha.ne']
  -- Unit mass and nonnegativity give integrability of the real density.
  have hI : Integrable (gammaPDFReal (a + 1) 1) := by
    simpa only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha' zero_lt_one _)] using
      integrable_toReal_of_lintegral_ne_top (hm (a + 1)).aemeasurable
        ((lintegral_gammaPDF_eq_one ha' zero_lt_one).trans_ne ENNReal.one_ne_top)
  have htop : ∀ᵐ x ∂volume, gammaPDF a 1 x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' (hm a) htop).2 ((hI.const_mul a).congr he.symm)
  · rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (hm a) htop,
      integral_congr_ae he, integral_const_mul, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ (gammaPDFReal_nonneg ha' zero_lt_one)) hI.aestronglyMeasurable]
    change a * (∫⁻ x, gammaPDF (a + 1) 1 x).toReal = a
    rw [lintegral_gammaPDF_eq_one ha' zero_lt_one, ENNReal.toReal_one, mul_one]

/-- The origin Gamma mean normalizes the unique probability tilt (S, `eq:RNderiv`,
lines 535–539, and `eq:Rdef`, lines 1365–1370). Weight the full-measure
positive derivative locus and push it forward to pinned pairs. The Gamma first
moment gives mass one, and Radon–Nikodym uniqueness determines the measure. -/
theorem nuHatTheta_existsUnique_provider (θ : Ioi (0 : ℝ)) :
    ∃! μ, IsProbabilityMeasure μ ∧ μ ≪ nuTheta θ ∧
      ∀ᵐ p ∂nuTheta θ, ∃ hp : p ∈ positiveGapDerivative,
        μ.rnDeriv (nuTheta θ) p = tiltDensity θ ⟨p, hp⟩ := by
  let := (nuTheta_X0 θ).1
  have hθ : 0 < 2 * θ.1 := mul_pos zero_lt_two θ.2
  -- The a.e. positive density integrates to one by the Gamma first moment.
  have hprob : IsProbabilityMeasure (tiltedMeasure θ) := by
    have hlaw := ((nuTheta_gap_gamma θ).1 0)
    obtain ⟨hI, hmean⟩ := gamma_mean_rate_one (2 * θ.1) hθ
    refine ⟨?_⟩
    rw [tiltedMeasure_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hlaw.integrable hI).const_mul _)
      ((ae_positiveGapDerivative θ).mono fun _ hp => mul_nonneg (by positivity) hp.2.le),
      integral_const_mul, hlaw.integral_eq, hmean, one_div_mul_cancel hθ.ne', ENNReal.ofReal_one]
  refine ⟨tiltedMeasure θ, ⟨hprob, ?_⟩, ?_⟩
  · -- The Radon–Nikodym derivative agrees with the weight on its positive locus.
    rw [tiltedMeasure_withDensity]
    refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
    have hd := Measure.rnDeriv_withDensity (nuTheta θ)
      ((measurable_const (a := 1 / (2 * θ.1))).mul (measurable_gapDerivative 0)).ennreal_ofReal
    exact (ae_positiveGapDerivative θ).mp (hd.mono fun _ h hp => ⟨hp, h⟩)
  · -- Absolute continuity reconstructs any other candidate from the same density.
    rintro μ ⟨hprobμ, ha, hd⟩
    let := hprobμ
    rw [tiltedMeasure_withDensity, ← Measure.withDensity_rnDeriv_eq _ _ ha]
    exact withDensity_congr_ae (hd.mono fun _ ⟨_, hp⟩ => hp)

end PathLaws.KS.TiltedShockLawLocal

end
