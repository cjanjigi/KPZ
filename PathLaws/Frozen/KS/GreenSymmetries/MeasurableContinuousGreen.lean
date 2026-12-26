-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenField
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Provider.KS.GreenSymmetries.MeasurableContinuousGreen

@[expose] public section

namespace PathLaws.KS

open MeasureTheory

/-- The strict-time Green readout in Dunlap–Sørensen, `prop:invariances`
(lines 984–987), is measurable on the continuous-field carrier.

Proof outline: apply `KPZErgodicity.measurable_physicalGreen`, which tests measurability
on coordinate evaluations and restores the deterministic heat factor. -/
theorem measurable_continuousGreen : Measurable continuousGreen :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.measurable_continuousGreen_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
