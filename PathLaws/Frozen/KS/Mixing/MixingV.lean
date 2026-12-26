-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Mixing.WeightedV

@[expose] public section

namespace PathLaws.KS

/-- The log-sum map V, S `eq:Vdef`, lines 845–849, with the domain from KS-E10. -/
noncomputable def mixingV (fMinus fPlus : ↥GreensCDRP.ckpz) : ↥GreensCDRP.ckpz :=
  weightedV ⟨1 / 2, by constructor <;> norm_num⟩ fMinus fPlus

end PathLaws.KS

end
-- FROZEN_ANCHOR_PREFIX_END
