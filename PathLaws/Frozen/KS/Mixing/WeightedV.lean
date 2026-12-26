-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Topology.CKPZ.ExpLog
public import PathLaws.Frozen.KS.Mixing.WeightedMemCicm

@[expose] public section

namespace PathLaws.KS

/-- The weighted log-sum map Ṽ, S `eq:tildeVdef`, lines 2103–2106. -/
noncomputable def weightedV (w : Set.Icc (0 : ℝ) 1)
    (fMinus fPlus : ↥GreensCDRP.ckpz) : ↥GreensCDRP.ckpz :=
  GreensCDRP.logCICM ⟨fun x => w.1 * Real.exp (fMinus.1 x) + (1 - w.1) * Real.exp (fPlus.1 x),
    weighted_mem_cicm (GreensCDRP.expCKPZ fMinus) (GreensCDRP.expCKPZ fPlus)
      w.1 (1 - w.1) w.2.1 (sub_nonneg.mpr w.2.2) (by linarith)⟩


end PathLaws.KS

end
-- FROZEN_ANCHOR_PREFIX_END
