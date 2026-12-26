module

public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import HermiteSobolev.Gaussian.WhiteNoiseExtension

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory

/-- For `thm:inv-n.ii`, equality of the forward laws transfers the witness
in `is_ergodic_tuple_initial` with the same initial measure. -/
theorem ergodic_tuple_initial_of_path_law_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (μ' : Measure Ω') {n : ℕ}
    (ν : Measure (RadonTuple n)) (S : QuotientEvolution Ω) (S' : QuotientEvolution Ω')
    (hlaw : tuplePathLaw μ ν S = tuplePathLaw μ' ν S')
    (hν : is_ergodic_tuple_initial μ S ν) :
    is_ergodic_tuple_initial μ' S' ν := by
  -- Retain the same two-sided stationary and ergodic path-law witness.
  rcases hν with ⟨Q, hprob, hstat, hforward, herg⟩
  exact ⟨Q, hprob, hstat, hforward.trans hlaw, herg⟩

/-- Choose the inclusion, canonical measure and white noise of `sec:WNsetting`,
then the Green field of `thm:She1` and the Busemann field of `cor:what->w`. -/
theorem exists_canonical_classification_inputs :
    ∃ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual),
      GreensCDRP.IsWhiteNoise P.1 W ∧
      (∀ f ω, W (ι.1 f) ω = HermiteSobolev.evaluation f ω) ∧
      ∃ Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual,
        GreensCDRP.IsNormalizedGreenField P.1 W Z ∧
        ∃ B : HermiteSobolev.HDual → SignedCocycle, is_original_noise_busemann P.1 W Z B := by
  obtain ⟨ι₀, hι, _⟩ := HermiteSobolev.Inclusion.exists_unique
  let ι : HermiteSobolev.Inclusion := ⟨ι₀, hι⟩
  obtain ⟨P₀, hP, _⟩ := HermiteSobolev.CanonicalMeasure.exists_unique ι
  let P : HermiteSobolev.CanonicalMeasure ι := ⟨P₀, hP⟩
  obtain ⟨W, hW, hrecall⟩ := HermiteSobolev.exists_white_noise_extension_provider ι P
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W hW
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι P W hW hrecall Z hZ
  exact ⟨ι, P, W, hW, hrecall, Z, hZ, B, hB⟩

end KPZErgodicity.RealizationTransfer.Proofs

end
