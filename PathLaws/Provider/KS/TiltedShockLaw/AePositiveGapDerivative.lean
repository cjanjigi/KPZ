module

public import PathLaws.Frozen.KS.TiltedShockLaw.PositiveGapDerivative
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
import PathLaws.Frozen.KS.TiltedShockLaw.X0ToHeightPairEmbedding
import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableSetPositiveGapDerivative
import PathLaws.Frozen.KS.QueueLaw.MeasurableQueueD
import all PathLaws.Provider.KS.TiltedShockLaw.QueueGapAux

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The derivative locus for the density in S, `eq:RNderiv`, lines 535–539, has full ν_θ measure. -/
theorem ae_positiveGapDerivative_provider (θ : Ioi (0 : ℝ)) :
    ∀ᵐ p ∂nuTheta θ, p ∈ positiveGapDerivative := by
  refine (ae_map_iff ((X0_toHeightPair_embedding θ).measurable.comp
    (measurable_queueD θ)).aemeasurable measurableSet_positiveGapDerivative).2
    (ae_of_all _ fun f => ?_)
  -- The guarded fundamental theorem of calculus gives a positive derivative.
  have hgap := queueGap_hasDerivAt θ f 0
  refine ⟨hgap.differentiableAt, ?_⟩
  change 0 < deriv (gap (queueD θ f).1.1 (queueD θ f).1.2) 0
  rw [hgap.deriv]
  exact inv_pos.mpr ((queueInput f).2.2 0).1.2

end PathLaws.KS.TiltedShockLawLocal

end
