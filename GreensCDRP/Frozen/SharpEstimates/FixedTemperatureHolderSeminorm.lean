module

public import GreensCDRP.Frozen.Assumptions.EndpointHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Setting.GreenFunction

@[expose] public section

namespace GreensCDRP

open scoped ENNReal

/-- The seminorm `|𝒵̃_β|_{C^{α,γ}(𝒱_{T,K})}` in `eq:rnHolder` for a continuous sample
at real inverse temperature `β), with `α,γ ∈ (0,1]` and `T,K > 0`. The frozen endpoint
seminorm uses `α` for both time coordinates and `γ` for both spatial coordinates. -/
noncomputable def fixedTemperatureHolderSeminorm (z : NormalizedGreenFunction)
    (α γ : Set.Ioc (0 : ℝ) 1) (T K : Set.Ioi (0 : ℝ)) (β : ℝ) : ℝ≥0∞ :=
  endpointHolderSeminorm α γ (timeSpaceBox T K) (fun q => z (⟨q.1, q.2.1⟩, β))

end GreensCDRP

end
