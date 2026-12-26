module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Frozen.KS.Mixing.CenteredMixingV
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KS.Spaces.MemPinnedIff
public import PathLaws.Queues.Basic
public import PathLaws.Brownian.DriftedLawsExistence
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Main.Green.BrownianStateInvariance
public import KPZErgodicity.Main.State.QuotientReadouts
public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import PathLaws.Frozen.KS.Spaces.Y0Borel
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.HasLaw

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

namespace VShapeLimitsLocal

/-- The inclusion of the pinned queue input in S `eq:Y0thetadef`
is a measurable embedding. -/
theorem Y0_toHeightPair_embedding_provider (θ : Ioi (0 : ℝ)) :
    MeasurableEmbedding (Y0.toHeightPair (θ := θ)) := by
  let unpin : HeightState × HeightState → HeightProfile × HeightProfile :=
    fun f => (f.1.1, f.2.1)
  have hm : Measurable unpin :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)
  have he := MeasurableEmbedding.subtype_coe (Y0_borel θ)
  refine ⟨fun a b hab => he.injective (congrArg unpin hab), ?_, ?_⟩
  · exact (measurable_fst.comp he.measurable).subtype_mk.prodMk
      (measurable_snd.comp he.measurable).subtype_mk
  · intro s hs
    have himage : Y0.toHeightPair '' s = unpin ⁻¹' (Subtype.val '' s) := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g, hg, rfl⟩
      · rintro ⟨g, hg, h⟩
        exact ⟨g, hg, Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h))⟩
    rw [himage]
    exact hm (he.measurableSet_image' hs)


end VShapeLimitsLocal

end PathLaws.KS

end
