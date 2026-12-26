module

public import PathLaws.Frozen.KS.Mixing.WeightedV
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap

@[expose] public section

namespace PathLaws.KS

open GreensCDRP KPZErgodicity Set

/-- The mixture Ṽ[ξ, f₋, f₊] restricted to pinned heights
(S, `eq:tildeVdef` and `eq:asconvergence`). -/
noncomputable def pinnedWeightedV (ξ : Icc (0 : ℝ) 1) (p : HeightState × HeightState) :
    HeightState :=
  ⟨weightedV ξ p.1.1 p.2.1, by
    have hminus := p.1.2
    have hplus := p.2.2
    change Real.log (ξ.1 * Real.exp (p.1.1.1 0) + (1 - ξ.1) * Real.exp (p.2.1.1 0)) = 0
    simp [hminus, hplus]⟩

end PathLaws.KS

end
