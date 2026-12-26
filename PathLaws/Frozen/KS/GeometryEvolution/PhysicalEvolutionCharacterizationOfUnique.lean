-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- On the unique-evolution locus, the guarded map is the unique jointly continuous
physical evolution of Dunlap–Sørensen, `eq:KPZ` (lines 859–874). -/
theorem physicalEvolution_characterization_of_unique
    (z : NormalizedGreenFunction) (hz : HasUniquePhysicalEvolution z) :
    is_physical_evolution z (physicalEvolution z hz) ∧
      ∀ H : PhysicalHeightEvolution, is_physical_evolution z H → H = physicalEvolution z hz :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.physicalEvolution_characterization_of_unique_provider z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
