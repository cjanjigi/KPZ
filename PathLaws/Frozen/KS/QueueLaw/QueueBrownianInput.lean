module

public import PathLaws.Frozen.KS.QueueLaw.MuTheta
public import PathLaws.Frozen.KS.QueueLaw.Y0ToHeightPair
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The independent drifted Brownian input law on 𝒴₀(θ)
(S, Definition 2.9, lines 1075–1084). -/
noncomputable def queueBrownianInput (θ : Ioi (0 : ℝ)) : Measure (Y0 θ) :=
  ((muTheta (-θ.1)).prod (muTheta θ.1)).comap Y0.toHeightPair

end PathLaws.KS

end
