module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension (SHEModel)
open scoped Topology NNReal ENNReal

/-- Each generator in `S9` preserves the ambient probability. -/
theorem AdmissibleRealization.action_preserving_provider {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω) (q : Symmetry) :
    MeasurePreserving (A.action q) A.probability A.probability :=
  A.hypotheses.2.2.2.2.2.1 _ (Subgroup.subset_closure ⟨q, rfl⟩)

end KPZErgodicity.RealizationTransfer

end
