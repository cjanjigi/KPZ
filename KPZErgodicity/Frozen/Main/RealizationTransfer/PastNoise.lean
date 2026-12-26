module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The augmented past field ℱ from `sec:prob-space` and `Bproc.indep`. -/
noncomputable abbrev pastNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (T : ℝ) : MeasurableSpace Ω :=
  ⨅ (b : ℝ) (_ : T < b), GreensCDRP.noiseSigma P W ⊥ b (EReal.bot_lt_coe b)

end KPZErgodicity.RealizationTransfer

end
