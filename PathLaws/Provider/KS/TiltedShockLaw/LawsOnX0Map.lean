module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaOnX0
import PathLaws.Frozen.KS.TiltedShockLaw.X0ToHeightPairEmbedding
import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaProbability
import PathLaws.Frozen.KS.QueueLaw.MeasurableQueueD

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The two laws on 𝒳₀(θ) push forward to their ambient versions
(S, `eq:alwaysinX0` and `eq:nuhatexpectation`, lines 1081–1086 and 1175–1186). -/
theorem lawsOnX0_map_provider (θ : Ioi (0 : ℝ)) :
    (nuThetaOnX0 θ).map X0.toHeightPair = nuTheta θ ∧
      (nuHatThetaOnX0 θ).map X0.toHeightPair = nuHatTheta θ := by
  have he := X0_toHeightPair_embedding θ
  have hfull : ∀ᵐ p ∂nuTheta θ, p ∈ range (X0.toHeightPair (θ := θ)) :=
    (ae_map_iff (he.measurable.comp (measurable_queueD θ)).aemeasurable he.measurableSet_range).2
      (ae_of_all _ fun f => mem_range_self (queueD θ f))
  refine ⟨(he.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem hfull), ?_⟩
  rw [nuHatThetaOnX0, he.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem ((nuHatTheta_probability θ).2.1.ae_le hfull)

end PathLaws.KS.TiltedShockLawLocal

end
