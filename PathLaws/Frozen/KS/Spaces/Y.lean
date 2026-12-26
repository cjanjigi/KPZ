module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The pair space 𝒴(θ), with slopes −θ and θ at both ends
(S, `eq:Ythetadef`, lines 823–827). -/
def Y (θ : Set.Ioi (0 : ℝ)) : Set (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) :=
  {p | Tendsto (fun x : ℝ => p.1.1 x / x) atTop (nhds (-θ.1)) ∧
    Tendsto (fun x : ℝ => p.1.1 x / x) atBot (nhds (-θ.1)) ∧
    Tendsto (fun x : ℝ => p.2.1 x / x) atTop (nhds θ.1) ∧
    Tendsto (fun x : ℝ => p.2.1 x / x) atBot (nhds θ.1)}

end PathLaws.KS

end
