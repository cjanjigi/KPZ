module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Frozen.KS.Spaces.Y

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The pair space 𝒳(θ) with strictly increasing height difference
(S, `eq:Xthetadef`, lines 832–835). -/
def X (θ : Set.Ioi (0 : ℝ)) : Set (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) :=
  {p | p ∈ Y θ ∧ StrictMono (fun x => p.2.1 x - p.1.1 x)}

end PathLaws.KS

end
