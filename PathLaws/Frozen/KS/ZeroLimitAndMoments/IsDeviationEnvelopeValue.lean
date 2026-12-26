module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationEnvelope

@[expose] public section

namespace PathLaws.KS

/-- The finite envelope value in `eq:Mdef`, S 2221–2225. -/
def IsDeviationEnvelopeValue (θ ε : ℝ) (f : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ h : f ∈ deviationFiniteLocus θ ε, m = deviationEnvelope θ ε ⟨f, h⟩

end PathLaws.KS

end
