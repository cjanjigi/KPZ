module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The Green field of `thm:She1` exists on an admissible realization, by
`GreensCDRP.Provider.exists_regular_normalizedGreenField` (`thm:rnreg`). -/
theorem exists_green_provider {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω) :
    ∃ Z, GreensCDRP.IsNormalizedGreenField A.probability A.noise Z := by
  -- Extract probability and white noise from the realization's hypotheses.
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  have hW : GreensCDRP.IsWhiteNoise A.probability A.noise := A.hypotheses.2.2.2.2.1
  -- Forget the additional regularity of the constructed field.
  obtain ⟨Z, hZ, _⟩ :=
    GreensCDRP.Provider.exists_regular_normalizedGreenField Ω A.probability A.noise hW
  exact ⟨Z, hZ⟩

/-- The Green fields of `thm:She1` have a common law, by
`normalizedGreenField_identDistrib_of_whiteNoise`. -/
theorem common_green_law_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : GreensCDRP.SpaceTimeNoise Ω) (W' : GreensCDRP.SpaceTimeNoise Ω')
    (hW : GreensCDRP.IsWhiteNoise P W) (hW' : GreensCDRP.IsWhiteNoise P' W')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField P' W' Z') :
    IdentDistrib Z Z' P P' := by
  -- Apply the universal law to the two supplied realizations.
  exact normalizedGreenField_identDistrib_of_whiteNoise P P' W W' hW hW' Z Z' hZ hZ'

end KPZErgodicity.RealizationTransfer.Proofs

end
