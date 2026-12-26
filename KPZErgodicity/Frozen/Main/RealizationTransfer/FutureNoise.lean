module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The augmented future field ℱ from `sec:prob-space` and `Bproc.indep`. -/
noncomputable abbrev futureNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (T : ℝ) : MeasurableSpace Ω :=
  ⨅ (a : ℝ) (_ : a < T), GreensCDRP.noiseSigma P W a ⊤ (EReal.coe_lt_top a)

end KPZErgodicity.RealizationTransfer

end
