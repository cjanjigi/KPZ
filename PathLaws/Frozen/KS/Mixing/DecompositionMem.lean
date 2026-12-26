-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Topology.CKPZ.ExpLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import PathLaws.Frozen.KS.Spaces.X
public import PathLaws.Frozen.KS.Spaces.V
public import PathLaws.Provider.KS.Spaces.Instances
import PathLaws.Provider.KS.Mixing.DecompositionMem

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- The decomposition height remains in the KPZ carrier (S Lemma 4.1,
`lem:A_map`, line 1921). -/
theorem decomposition_mem (f : ↥GreensCDRP.ckpz) (t : ℝ) :
    (fun x : ℝ => f.1 x - Real.log ((Real.exp (t * x) + 1) / 2)) ∈ GreensCDRP.ckpz :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.decomposition_mem_provider f t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
