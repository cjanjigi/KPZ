module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Frozen.KS.Mixing.MixingV

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The triple map (f₋, f₊) ↦ (f₋, f₊, V[f₋, f₊])
(S, `eq:Vdef`, lines 845–849, and Theorem 1.8(ii), KS-E5).
For pinned inputs the log-sum is already pinned. -/
noncomputable def shockTriple (p : HeightState × HeightState) :
    HeightState × HeightState × HeightState :=
  (p.1, p.2, ⟨mixingV p.1.1 p.2.1, by
    change Real.log (1 / 2 * Real.exp (p.1.1.1 0) + (1 - 1 / 2) * Real.exp (p.2.1.1 0)) = 0
    rw [p.1.2, p.2.2, Real.exp_zero, mul_one, mul_one, add_sub_cancel]
    exact Real.log_one⟩)

end PathLaws.KS.TiltedShockLawLocal

end
