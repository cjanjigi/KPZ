-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Probability.IdentDistrib
public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenField
public import PathLaws.Frozen.KS.GreenSymmetries.SpaceReflectedGreen
import PathLaws.Provider.KS.GreenSymmetries.ContinuousGreenSpaceReflectionIdentDistrib

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The first equality in Dunlap–Sørensen, `eq:Z_reflect` (lines 993–995),
identifies the whole Green field with its spatial reflection in law.

Proof outline: specialize `KPZHorizon.she_green_reflection_invariant_provider` at
temperature one. -/
theorem continuousGreen_spaceReflection_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    IdentDistrib (fun ω => continuousGreen (Z ω)) (fun ω => spaceReflectedGreen (Z ω)) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.continuousGreen_spaceReflection_identDistrib_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
