-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.Mixing.CenteredMixingWeight
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight

import PathLaws.Provider.KS.Mixing.CenteredMixingV

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- S `eq:tildeVreln`, lines 2098–2111: centering the log-sum gives the
weighted log-sum of the centered heights. Proof outline: factor the exponentials
at zero and cancel their normalizing sum. -/
theorem centered_mixingV (fMinus fPlus : ↥GreensCDRP.ckpz) :
    spatialCenterHeight 0 (mixingV fMinus fPlus) =
      weightedV (centeredMixingWeight fMinus fPlus)
        (spatialCenterHeight 0 fMinus) (spatialCenterHeight 0 fPlus) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.centered_mixingV_provider fMinus fPlus
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
