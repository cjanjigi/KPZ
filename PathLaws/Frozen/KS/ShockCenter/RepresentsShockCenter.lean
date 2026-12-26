module

public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
public import PathLaws.Frozen.KS.Spaces.X0

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The pinned pair `q` represents π_Sh[p] in the law in S, `lem:idempotence`,
lines 1236–1238, using the centering formula in `eq:piShdef`, lines 1147–1154. -/
def representsShockCenter (θ : Set.Ioi (0 : ℝ)) (p : ↥ckpz × ↥ckpz)
    (q : KPZErgodicity.HeightState × KPZErgodicity.HeightState) : Prop :=
  ∃ hp : p ∈ X θ, Prod.map Subtype.val Subtype.val q = shockCenter θ p hp


end PathLaws.KS

end
