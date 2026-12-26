-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.QueueD
import PathLaws.Provider.KS.QueueLaw.QueueDApply

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, `eq:Ddef`, lines 1066–1072. The queue keeps f₋ and gives f₊ the
logarithmic ratio of the finite positive past integrals. -/
-- Evaluate KH's unit-temperature queue and use pinning to identify its normalizer.
theorem queueD_apply (θ : Ioi (0 : ℝ)) (f : Y0 θ) (x : ℝ) :
    let p := queueInput f
    let kernel := queueKernel unitTemperature p.1.1 p.1.2
    let I := queueIntegral unitTemperature p
    IntegrableOn (kernel x) (Iic x) ∧ IntegrableOn (kernel 0) (Iic 0) ∧
      0 < I x ∧ 0 < I 0 ∧
      ((queueD θ f).1.1.1 x, (queueD θ f).1.2.1 x) =
        (f.1.1.1 x, f.1.2.1 x + Real.log (I x / I 0)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.queueD_apply_provider θ f x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
