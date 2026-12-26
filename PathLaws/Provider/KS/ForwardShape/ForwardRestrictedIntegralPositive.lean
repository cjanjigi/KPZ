module

public import PathLaws.Frozen.KS.ForwardShape.ForwardSourceInterval
public import GreensCDRP.Noise.SpaceTimeNoise
import PathLaws.Provider.KS.PhysicalEvolution.PhysicalEvolutionExistsUniqueAe
import GreensCDRP.Continuity.Provider.RnPolynomialBounds
import GreensCDRP.Continuity.RnPolynomialReadouts
import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape
import KPZInvariance.SettingAux
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory KPZErgodicity

private theorem affine_mem_ckpz (θ : ℝ) : (fun x : ℝ => θ * x) ∈ ckpz := by
  -- The affine height is continuous and has the linear envelope |θ| |x|.
  let f : C(ℝ, ℝ) := ⟨fun x => θ * x, continuous_const.mul continuous_id⟩
  have hbound (x : ℝ) : f x ≤ 0 + |θ| * |x| := by
    change θ * x ≤ 0 + |θ| * |x|
    rw [zero_add, ← abs_mul]
    exact le_abs_self _
  -- The Gaussian-weighted exponential is integrable for every positive weight.
  exact ⟨f.continuous, fun a ha =>
    (KPZInvariance.integrable_gaussian_exp_of_linear_envelope f 0 |θ| hbound a ha).lintegral_lt_top⟩

private theorem forwardSourceInterval_volume_pos (I : VelocityInterval)
    (t : Set.Ioi (0 : ℝ)) : 0 < volume (forwardSourceInterval I t) := by
  -- The interval is the real preimage of an open extended-real interval.
  have hopen : IsOpen (forwardSourceInterval I t) :=
    isOpen_Ioo.preimage continuous_coe_real_ereal
  -- Scaling any real velocity strictly between the endpoints gives a source point.
  obtain ⟨v, hv₁, hv₂⟩ := EReal.exists_between_coe_real I.2
  have ht : 0 < (t.1 : EReal) := EReal.coe_pos.mpr t.2
  have hdiv : ((v * t.1 : ℝ) : EReal) / (t.1 : EReal) = (v : EReal) := by
    rw [← EReal.coe_div, mul_div_cancel_right₀ _ t.2.ne']
  have hne : (forwardSourceInterval I t).Nonempty := by
    refine ⟨v * t.1, ?_⟩
    change I.1.1 * (t.1 : EReal) < ((v * t.1 : ℝ) : EReal) ∧
      ((v * t.1 : ℝ) : EReal) < I.1.2 * (t.1 : EReal)
    exact ⟨(EReal.lt_div_iff ht (EReal.coe_ne_top _)).mp (hdiv.symm ▸ hv₁),
      (EReal.div_lt_iff ht (EReal.coe_ne_top _)).mp (hdiv.symm ▸ hv₂)⟩
  exact hopen.measure_pos volume hne

/-- The forward restricted convolution in Dunlap–Sørensen, Lemma 2.6
(`lem:shapefn`, with KS-E12), is integrable and strictly positive on one
full-probability event. The full convolution comes from
`physical_evolution_existsUnique_ae_provider` and pointwise positivity from
`KPZErgodicity.tiltedVelocityIntegrand_pos`. -/
theorem forward_restricted_integral_positive_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ : ℝ) (I : VelocityInterval) (t r y : ℝ)
      (ht : 0 < t) (htr : 0 < t + r),
      IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
        (forwardSourceInterval I ⟨t, ht⟩) ∧
      0 < (∫ x in forwardSourceInterval I ⟨t, ht⟩,
        tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) := by
  -- Take the common event for physical evolution and the reciprocal kernel bound.
  filter_upwards [physical_evolution_existsUnique_ae_provider P W hW Z hZ,
    GreensCDRP.Provider.normalizedGreenField_quartic_bounds_ae Ω P W hW Z hZ]
    with ω hevolution hbounds
  obtain ⟨H, hH, _⟩ := hevolution
  have hkernel := (GreensCDRP.Continuity.polynomial_bounds_readout (Z ω) hbounds).1
  let hz : PositiveGreenFunction :=
    ⟨Z ω, fun p => hkernel p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 1 p.2⟩
  intro θ I t r y ht htr
  -- The full convolution for the affine initial height is integrable.
  have hfull : Integrable (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr) :=
    (hH.2.1 ⟨fun x => θ * x, affine_mem_ckpz θ⟩ 0 (t + r) htr y).1
  have hrestricted : IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
      (forwardSourceInterval I ⟨t, ht⟩) := hfull.integrableOn
  refine ⟨hrestricted, ?_⟩
  -- The Green kernel and the exponential tilt are positive at every source point.
  have hpos (x : ℝ) : 0 < tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x :=
    tiltedVelocityIntegrand_pos hz θ 0 (t + r) y x htr
  have hsupport : Function.support (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr) =
      Set.univ := Set.eq_univ_of_forall fun x => (hpos x).ne'
  -- The restricted integral sees the entire positive-volume source interval.
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => (hpos x).le) hrestricted).mpr
  rw [hsupport, Set.univ_inter]
  exact forwardSourceInterval_volume_pos I ⟨t, ht⟩

end PathLaws.KS

end
