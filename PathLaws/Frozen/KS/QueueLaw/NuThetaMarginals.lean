-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
import PathLaws.Provider.KS.QueueLaw.NuThetaMarginals

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, after `eq:nuthetadef`, lines 397–402, with erratum KS-E2.
The marginals of the pinned pair law ν_θ are μ_{−θ} and μ_θ. -/
-- The first coordinate stays fixed. Use KH `mu_coordinate_brownian` for the second.
theorem nuTheta_marginals (θ : Ioi (0 : ℝ)) :
    Measure.map Prod.fst (nuTheta θ) = muTheta (-θ.1) ∧
      Measure.map Prod.snd (nuTheta θ) = muTheta θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.nuTheta_marginals_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
