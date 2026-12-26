module

public import KPZErgodicity.Main.Synchronization.CanonicalBusemannInputs
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import GreensCDRP.Chaos.Provider.RnFieldAeEq

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter

/-- A measure-preserving noise factor identifies the normalized Green fields, by
`GreensCDRP.isNormalizedGreenField_comp_measurePreserving`,
`KPZErgodicity.normalizedGreenField_congr_noise`, and
`GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise` (CDRP `thm:She1`). -/
theorem green_eq_of_noise_factor {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    {π : Ω → Ω'} (hπ : MeasurePreserving π μ ν)
    {W : GreensCDRP.SpaceTimeNoise Ω} {W' : GreensCDRP.SpaceTimeNoise Ω'}
    (hW : GreensCDRP.IsWhiteNoise μ W)
    (hnoise : ∀ f, W f =ᵐ[μ] W' f ∘ π)
    {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField ν W' Z') :
    Z =ᵐ[μ] Z' ∘ π := by
  -- Pull back the target field and its chaos witnesses along the same factor map.
  have hpull := GreensCDRP.isNormalizedGreenField_comp_measurePreserving hπ hZ'
  -- Identify its noise coordinates with those of the source field.
  have hcommon := normalizedGreenField_congr_noise hpull (fun f => (hnoise f).symm)
  -- Same-noise uniqueness identifies the continuous fields on one event.
  exact GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise
    Ω μ W hW Z (Z' ∘ π) hZ hcommon

end KPZErgodicity.RealizationTransfer.Proofs
