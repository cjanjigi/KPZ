module

public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Setting.GreenFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace GreensCDRP

open scoped ENNReal

/-- The readout `sup_{(s,y,t,x,β) ∈ 𝒱_{T,K} × [-B,B]} |𝒵̃_β(t,x | s,y)|^a` in
`cor:growth`(i) for a continuous sample and positive cutoffs `T,K,B`. The orders
`a = p` and `a = -p` give the power and reciprocal-power readouts, respectively. -/
noncomputable def temperatureWindowPowerSup (z : NormalizedGreenFunction) (a : ℝ)
    (T K B : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-(B : ℝ)) (B : ℝ)),
    ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ a

end GreensCDRP

end
