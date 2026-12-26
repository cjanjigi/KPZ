module

public import PathLaws.Frozen.KS.TiltedShockLaw.Gap
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Notation for d′ in S, `eq:deriv-intro`, lines 570–575.
The queue law supplies differentiability almost surely. -/
scoped notation "gapDerivative" => (fun (fMinus fPlus : HeightProfile) => deriv (gap fMinus fPlus))

end PathLaws.KS.TiltedShockLawLocal

end
