-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Polymer.GridCoordinates
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Setting.GreenFunction
public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.G
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Tuple
public import PathLaws.Frozen.KS.HalfLineGrid.GridTimes
import PathLaws.Provider.KS.HalfLineGrid.GridTimesStrictMono

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The ordered endpoint and mesh times in S, `eq:phiepsdef` and `eq:Gepsdef`, are strictly increasing. -/
theorem gridTimes_strictMono (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) :
    StrictMono (gridTimes ε s t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.gridTimes_strictMono_provider ε s t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
