module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaOnX0
import PathLaws.Frozen.KS.TiltedShockLaw.X0ToHeightPairEmbedding
import PathLaws.Frozen.KS.TiltedShockLaw.LawsOnX0Map
import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaProbability
import PathLaws.Frozen.KS.QueueLaw.NuThetaX0

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The two laws in S, `eq:nuhatexpectation`, lines 1175–1186, are probabilities on 𝒳₀(θ). -/
theorem lawsOnX0_probability_provider (θ : Ioi (0 : ℝ)) :
    IsProbabilityMeasure (nuThetaOnX0 θ) ∧ IsProbabilityMeasure (nuHatThetaOnX0 θ) := by
  have he := (X0_toHeightPair_embedding θ).measurable
  exact ⟨(Measure.isProbabilityMeasure_map_iff he.aemeasurable).1
    ((lawsOnX0_map θ).1.symm ▸ (nuTheta_X0 θ).1),
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).1
      ((lawsOnX0_map θ).2.symm ▸ (nuHatTheta_probability θ).1)⟩

end PathLaws.KS.TiltedShockLawLocal

end
