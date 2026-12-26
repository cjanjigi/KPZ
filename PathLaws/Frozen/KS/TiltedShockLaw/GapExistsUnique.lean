-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.Gap
public import PathLaws.Frozen.KS.Spaces.X0
import PathLaws.Provider.KS.TiltedShockLaw.GapExistsUnique

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Each gap level is the unique shock zero of the offset pair (S, `eq:bfdef`, lines 1142–1146 and 1188–1192). -/
theorem gap_existsUnique (θ : Ioi (0 : ℝ)) (p : X0 θ) (ζ : ℝ) :
    ∃! x : ℝ, gap p.1.1 p.1.2 x = ζ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.gap_existsUnique_provider θ p ζ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
