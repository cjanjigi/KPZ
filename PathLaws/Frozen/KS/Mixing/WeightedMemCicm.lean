-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Topology.CKPZ.ExpLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import PathLaws.Provider.KS.Mixing.WeightedMemCicm

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology

/-- Nonnegative, nontrivial linear combinations preserve CICM (S `eq:tildeVdef`, lines 2103–2106). -/
theorem weighted_mem_cicm (f g : ↥GreensCDRP.cicm) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (fun x => a * f.1 x + b * g.1 x) ∈ GreensCDRP.cicm :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.weighted_mem_cicm_provider f g a b ha hb hab
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
