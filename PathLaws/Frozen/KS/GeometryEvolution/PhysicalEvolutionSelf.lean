-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionSelf

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- On the time diagonal the physical height equals its initial profile.
Dunlap–Sørensen, `eq:SHE` and `eq:KPZ` in `sec:preliminaries` (lines 859–874).

Unfold the branch for equal times, which implements the Dirac initial condition. -/
theorem physicalEvolution_self (z : NormalizedGreenFunction)
    (hz : HasUniquePhysicalEvolution z)
    (f : ↥ckpz) (s : ℝ) :
    physicalEvolution z hz (f, ⟨(s, s), le_rfl⟩) = f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.physicalEvolution_self_provider z hz f s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
