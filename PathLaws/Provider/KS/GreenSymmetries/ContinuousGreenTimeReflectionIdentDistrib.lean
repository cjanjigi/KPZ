module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Probability.IdentDistrib
public import PathLaws.Frozen.KS.GreenSymmetries.SpaceReflectedGreen
public import PathLaws.Frozen.KS.GreenSymmetries.TimeReflectedGreen
import GreensCDRP.CanonicalNoise.Provider.CanonicalCdrpCovariances
import GreensCDRP.CanonicalNoise.Provider.ExistsCompletedCdrpModel
import GreensCDRP.Symmetry.Provider.RnReflection
import KPZErgodicity.Main.Provider.GenericSpeed.GreenLawTransport
import KPZErgodicity.Main.Provider.RealizationTransfer.CommonGreenLaw
import KPZHorizon.Provider.SHE.Green.SheGreenReflectionInvariant

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The second equality in Dunlap–Sørensen, `eq:Z_reflect`, identifies the spatially
and temporally reflected whole Green fields in law. Apply Green covariance on the
completed canonical model, transfer the law to the given realization, and compose
with the horizon spatial reflection law. -/
theorem continuousGreen_timeReflection_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    IdentDistrib (fun ω => spaceReflectedGreen (Z ω))
      (fun ω => timeReflectedGreen (Z ω)) P P := by
  -- The completed canonical model supplies a normalized Green field and both noise actions.
  obtain ⟨ι, U, R, μ, Wc, G, hWc, hrecall, hG, _, hModel⟩ :=
    exists_completed_cdrp_model_provider
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma μ.val
  let Pc := HermiteSobolev.completedMeasure μ.val
  obtain ⟨_, _, hProb, _, hWhite, _, Zc, hZc⟩ := hModel
  let : IsProbabilityMeasure Pc := hProb
  obtain ⟨_, _, _, hPreserving, _, hTime, hSpace, _⟩ :=
    canonical_cdrp_covariances_provider ι U R μ Wc G hWc hrecall hG
  have hCov := GreensCDRP.Provider.greenFunction_and_normalizedGreen_reflection_covariance
    HermiteSobolev.HDual Pc Wc hWhite Zc hZc (G .timeReflection) (G .spaceReflection)
    (hPreserving .timeReflection) (hPreserving .spaceReflection) hTime hSpace

  -- Restrict the Green covariance including its heat factors to strict time at temperature one.
  have hReflected :
      ((timeReflectedGreen ∘ Zc) ∘ G .timeReflection) =ᵐ[Pc] continuousGreen ∘ Zc := by
    filter_upwards [hCov] with ω hω
    apply ContinuousMap.ext
    intro p
    exact (hω.2 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 1 p.2).1
  have hMeasGreen : Measurable continuousGreen := KPZErgodicity.measurable_physicalGreen
  have hMeasTime : Measurable timeReflectedGreen := by
    unfold timeReflectedGreen
    exact (ContinuousMap.continuous_precomp _).measurable.comp hMeasGreen

  -- Precomposing with the canonical time reflection preserves the reflected field's law.
  have hMeasCanonical := hMeasTime.comp hZc.1
  have hPreserve := hPreserving .timeReflection
  have hSameLaw : IdentDistrib (timeReflectedGreen ∘ Zc)
      ((timeReflectedGreen ∘ Zc) ∘ G .timeReflection) Pc Pc := by
    refine ⟨hMeasCanonical.aemeasurable, (hMeasCanonical.comp hPreserve.measurable).aemeasurable, ?_⟩
    rw [← Measure.map_map hMeasCanonical hPreserve.measurable, hPreserve.map_eq]
  have hCanonical := hSameLaw.trans
    (IdentDistrib.of_ae_eq hSameLaw.aemeasurable_snd hReflected)

  -- Transfer both readouts of the common normalized field law to the given realization.
  have hCommon := KPZErgodicity.RealizationTransfer.common_green_law_provider
    P Pc W Wc hW hWhite Z Zc hZ hZc
  have hTimeLaw := (hCommon.comp hMeasTime).trans
    (hCanonical.trans (hCommon.comp hMeasGreen).symm)

  -- The spatial and temporal reflections both have the original strict-time field's law.
  have hSpaceLaw := KPZHorizon.she_green_reflection_invariant_provider P W hW Z hZ 1 one_pos
  exact hSpaceLaw.symm.trans hTimeLaw.symm

end PathLaws.KS

end
