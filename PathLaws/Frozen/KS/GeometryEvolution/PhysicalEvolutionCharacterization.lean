-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCharacterization

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- The guarded map is the unique physical evolution almost surely for the shared
Green field, as in Dunlap–Sørensen, `eq:KPZ` (lines 859–874). -/
theorem physicalEvolution_characterization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ hz : HasUniquePhysicalEvolution (Z ω),
      is_physical_evolution (Z ω) (physicalEvolution (Z ω) hz) ∧
      ∀ H : PhysicalHeightEvolution,
        is_physical_evolution (Z ω) H → H = physicalEvolution (Z ω) hz :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.physicalEvolution_characterization_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
