module

public import GreensCDRP.Frozen.Assumptions.EndpointHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TimeSpaceGapBox
public import GreensCDRP.Setting.GreenFunction

@[expose] public section

namespace GreensCDRP

open scoped ENNReal

/-- The seminorm `|𝒵̃_β|_{C^{α,γ}(𝒱_{T,K,δ})}` in `eq:rnHoldergap` for a continuous
sample at real inverse temperature `β`, with `α,γ ∈ (0,1]` and `T,K,δ > 0`. The
endpoint seminorm uses `α` for time and `γ` for space and restricts both quadruples
in the Hölder quotient to the box with `t - s ≥ δ`. -/
noncomputable def fixedTemperatureGapHolderSeminorm (z : NormalizedGreenFunction)
    (α γ : Set.Ioc (0 : ℝ) 1) (T K δ : Set.Ioi (0 : ℝ)) (β : ℝ) : ℝ≥0∞ :=
  endpointHolderSeminorm α γ (timeSpaceGapBox T K δ)
    (fun q => z (⟨q.1, le_of_lt (show q.1.1 < q.1.2.2.1 from q.2.1)⟩, β))

end GreensCDRP

end
