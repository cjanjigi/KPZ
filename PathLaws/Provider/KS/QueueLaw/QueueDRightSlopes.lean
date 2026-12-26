module

public import PathLaws.Frozen.KS.QueueLaw.QueueD
public import PathLaws.Frozen.KS.QueueLaw.HasRightSlope

@[expose] public section

namespace PathLaws.KS

open Filter Set

/-- The queue output has the two right slopes in S, `eq:Ddef` (kpz-shocks.tex,
lines 1066–1072). The paper cites GRASS-23, Lemmas 2.2–2.3, for the mapping
into `X₀(θ)`. The first projection is the right slope of the first coordinate
`f₋`; the second is the right slope of the departure coordinate. In Lean,
`queuePair_mem_X0` proves the certificate that `queueD` packages, and its
departure right-slope field is derived directly from the input slopes and
integrability guards: `log_queueIntegral_right_slope` proves the logarithmic
integral squeeze, which `queue_departure_right_slope` applies (QueueDAux.lean,
lines 14–96 and 112–131). -/
theorem queueD_right_slopes_provider (θ : Ioi (0 : ℝ)) (f : Y0 θ) :
    has_right_slope (queueD θ f).1.1.1 (-θ.1) ∧
      has_right_slope (queueD θ f).1.2.1 θ.1 := by
  exact ⟨(queueD θ f).2.1.1.1, (queueD θ f).2.1.1.2.2.1⟩

end PathLaws.KS

end
