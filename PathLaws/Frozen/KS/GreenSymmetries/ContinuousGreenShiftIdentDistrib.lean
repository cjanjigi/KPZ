-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Probability.IdentDistrib
public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenField
public import PathLaws.Frozen.KS.GreenSymmetries.ShiftedGreen
import PathLaws.Provider.KS.GreenSymmetries.ContinuousGreenShiftIdentDistrib

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The space-time shift in Dunlap–Sørensen, `eq:Z_shift` (lines 989–991),
preserves the law of the whole strict-time field.

Proof outline: specialize `KPZHorizon.she_green_shift_invariant_provider` at temperature
one and orient the equality as in `eq:Z_shift`. -/
theorem continuousGreen_shift_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) (u a : ℝ) :
    IdentDistrib (fun ω => shiftedGreen (Z ω) u a) (fun ω => continuousGreen (Z ω)) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.continuousGreen_shift_identDistrib_provider P W hW Z hZ u a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
