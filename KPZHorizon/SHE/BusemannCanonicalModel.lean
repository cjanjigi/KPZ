module

public import HermiteSobolev.Space.ProbabilitySpaceModel
public import KPZHorizon.Provider.SHE.Green.ExistsSheGreen
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann

@[expose] public section

open MeasureTheory KPZErgodicity

namespace KPZHorizon

/-- One original canonical model supplies the characterized unit-temperature
Busemann field used in H `thm:SHEbuse` and JRS `cor:what->w`, using
`exists_she_green_provider` and `exists_original_noise_busemann_provider`. -/
theorem exists_canonical_horizon_busemann :
    ∃ (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
      (_R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (B : HermiteSobolev.HDual → SignedCocycle),
      GreensCDRP.IsWhiteNoise P.1 W ∧
      (∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω) ∧
      GreensCDRP.IsNormalizedGreenField P.1 W Z ∧
      is_original_noise_busemann P.1 W Z B := by
  -- Choose the canonical noise and its original probability measure once.
  obtain ⟨ι, U, R, P, W, _, hW, hrecall, _⟩ :=
    HermiteSobolev.exists_probability_space_model_provider
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Construct the Green field and Busemann field on that same noise.
  obtain ⟨Z, hZ, _⟩ := exists_she_green_provider P.1 W hW
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι P W hW hrecall Z hZ
  exact ⟨ι, U, R, P, W, Z, B, hW, hrecall, hZ, hB⟩

end KPZHorizon

end
