module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightProfile

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The unique crossing in Theorem 1.8(i) (S, `eq:hplusishminus`, lines 545–550). -/
def isShockCrossing (fMinus fPlus : HeightProfile) (b : ℝ) : Prop :=
  ∀ x, fMinus.1 x = fPlus.1 x ↔ x = b

end PathLaws.KS.TiltedShockLawLocal

end
