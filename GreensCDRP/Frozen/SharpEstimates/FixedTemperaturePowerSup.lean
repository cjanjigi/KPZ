module

public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Setting.GreenFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace GreensCDRP

open scoped ENNReal

/-- The readout `sup_{(s,y,t,x) ∈ 𝒱_{T,K}} |𝒵̃_β(t,x | s,y)|^a` in `cor:growth`(ii)
for a continuous sample, positive cutoffs `T,K` and real `β`. The orders `a = p` and
`a = -p` give the power and reciprocal-power readouts, respectively. -/
noncomputable def fixedTemperaturePowerSup (z : NormalizedGreenFunction) (a : ℝ)
    (T K : Set.Ioi (0 : ℝ)) (β : ℝ) : ℝ≥0∞ :=
  ⨆ q : ↥(timeSpaceBox T K), ENNReal.ofReal |z (⟨q.1, q.2.1⟩, β)| ^ a

end GreensCDRP

end
