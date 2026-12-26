module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The V-shaped space 𝒱(θ) (S, `eq:Vthetadef`, lines 840–844). -/
def V (θ : Set.Ioi (0 : ℝ)) : Set ↥GreensCDRP.ckpz :=
  {f | Tendsto (fun x : ℝ => f.1 x / |x|) atTop (nhds θ.1) ∧
    Tendsto (fun x : ℝ => f.1 x / |x|) atBot (nhds θ.1)}

end PathLaws.KS

end
