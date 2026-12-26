module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The ambient space Ω, noise W and automorphisms of `sec:prob-space`, `S7` and `S9`. -/
structure AdmissibleRealization (Ω : Type*) [m : MeasurableSpace Ω] where
  /-- The topology of Ω. -/
  topology : TopologicalSpace Ω
  /-- The ambient probability ℙ. -/
  probability : Measure Ω
  /-- The space-time white noise W. -/
  noise : GreensCDRP.SpaceTimeNoise Ω
  /-- The action on L² in `S7`. -/
  U : L2Actions
  /-- The given automorphisms in `S9`. -/
  action : Symmetry → @Homeomorph Ω Ω topology topology
  /-- The temporal shifts θ compose pointwise, as used by the skew-product
  flow in `app:RDS` (lines 6849–6852). -/
  shift_add : ∀ u v ω, action (.shift (u + v) 0) ω =
    action (.shift u 0) (action (.shift v 0) ω)
  /-- The standing hypotheses, with mixing on the noise σ-algebra. -/
  hypotheses : @SatisfiesProbabilitySpaceHypotheses Ω topology m probability noise U action

end KPZErgodicity.RealizationTransfer

end
