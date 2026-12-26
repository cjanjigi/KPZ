module

public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The slope at the right end of a height profile in S, `eq:Ythetadef`, lines 823–827. -/
def has_right_slope (f : ℝ → ℝ) (ρ : ℝ) : Prop :=
  Tendsto (fun x : ℝ => f x / x) atTop (𝓝 ρ)

end PathLaws.KS

end
