-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.Gap
public import PathLaws.Frozen.KS.TiltedShockLaw.ReanchoredWeight
public import PathLaws.Frozen.KS.QueueLaw.QueueD
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import PathLaws.Provider.KS.TiltedShockLaw.QueueGapDerivative

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The output gap is C¹ with the reciprocal derivative formula
(S, `eq:deriv-intro`, lines 570–575). Differentiate the positive cumulative
weight by the fundamental theorem of calculus and apply the log chain rule. -/
theorem queue_gap_derivative (θ : Ioi (0 : ℝ)) (f : Y0 θ) :
    let p := queueD θ f
    let d := gap p.1.1 p.1.2
    ContDiff ℝ 1 d ∧ ∀ x : ℝ,
      IntegrableOn (queueKernel unitTemperature (queueInput f).1.1 (queueInput f).1.2 x) (Iic x) ∧
      0 < reanchoredWeight f x ∧
      HasDerivAt d (reanchoredWeight f x)⁻¹ x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.queue_gap_derivative_provider θ f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
