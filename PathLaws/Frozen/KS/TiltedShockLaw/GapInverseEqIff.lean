-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.GapInverse
import PathLaws.Provider.KS.TiltedShockLaw.GapInverseEqIff

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The inverse coordinate is the unique point with gap ζ (S, `eq:dividebyL`, lines 1188–1204). -/
theorem gapInverse_eq_iff {θ : Ioi (0 : ℝ)} (p : X0 θ) (ζ x : ℝ) :
    gapInverse p ζ = x ↔ gap p.1.1 p.1.2 x = ζ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.gapInverse_eq_iff_provider p ζ x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
