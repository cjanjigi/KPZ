-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Mixing.WeightedV
public import PathLaws.Provider.KS.Spaces.Instances

@[expose] public section

namespace PathLaws.KS

open scoped PathLaws.KS.SpaceInstances

/-- The centered mixing weight in S `eq:tildeVreln`, line 2110. -/
noncomputable def centeredMixingWeight (fMinus fPlus : ↥GreensCDRP.ckpz) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨(1 + Real.exp (fPlus.1 0 - fMinus.1 0))⁻¹, by
    constructor
    · positivity
    · have h : 0 ≤ Real.exp (fPlus.1 0 - fMinus.1 0) := (Real.exp_pos _).le
      exact (inv_le_one₀ (by linarith)).2 (by linarith)⟩

end PathLaws.KS

end
-- FROZEN_ANCHOR_PREFIX_END
