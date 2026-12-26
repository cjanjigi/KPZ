-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianIntervalIntegral
import PathLaws.Provider.KS.ZeroLimitAndMoments.BrownianIntervalIntegralIntegrablePos

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- The interval integral in `lem:R1moments`, S lines 2602–2610, is integrable
in its spatial variable and strictly positive. The integrand is continuous on a
compact interval and has a positive minimum there. -/
theorem brownian_intervalIntegral_integrable_pos (lambda : Ioi (0 : ℝ)) (f : C(ℝ, ℝ)) :
    IntegrableOn (fun y => Real.exp (f y + (lambda : ℝ) * y)) (Icc (-1) 0) ∧
      0 < (brownianIntervalIntegral lambda f).val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.brownian_intervalIntegral_integrable_pos_provider lambda f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
