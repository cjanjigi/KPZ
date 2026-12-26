module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSols
public import KPZErgodicity.Main.Provider.TupleClassification.BusemannTupleInitialStationaryTotallyErgodic
public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarStaticRatioLimit
public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarExtensionRatioWeakLimit

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs
open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- For thm:inv-n.i, the accepted provider supplies stationarity and total ergodicity of the two-sided Busemann tuple path law. -/
theorem canonical_busemann_tuple_stationary_totally_ergodic_provider : type_of% (@KPZErgodicity.busemann_tuple_stationary_totally_ergodic_provider)
  := KPZErgodicity.busemann_tuple_stationary_totally_ergodic_provider

/-- For thm:inv-n.i, the accepted provider evolves the time-zero class law by Sols-n and identifies its forward path law. -/
theorem canonical_busemann_tuple_initial_stationary_totally_ergodic_provider : type_of% (@KPZErgodicity.busemann_tuple_initial_stationary_totally_ergodic_provider)
  := KPZErgodicity.busemann_tuple_initial_stationary_totally_ergodic_provider

/-- For thm:inv-n.ii, the accepted Sols-n provider classifies the tuple law; this adapter keeps its unchanged S and packages its graph and measurability proofs as IsSols. -/
theorem canonical_ergodic_tuple_classification_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (n : ℕ) :
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      IsSols (Ω := NullMeasurableSpace HDual P.1) Z S ∧
      ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
        is_ergodic_tuple_initial
          (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1) S ν →
        (∀ i : Fin n, ν {q | q i = cemeteryClass} = 0) →
        ν (continuousTupleClasses n) = 1 ∧
        ∃ am ap : Fin n → ℝ,
          (∀ i, am i ≤ ap i) ∧
          (∀ᵐ q ∂ν, ∀ i, has_class_log_slopes (q i) (am i) (ap i)) ∧
          ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
            (∀ i, am i = ap i) ∧ ν = busemannTupleClassLaw P.1 B am 0)
    := by
  -- Retain the provider's evolution and regroup its two properties.
  obtain ⟨S, hgraph, hmeas, hclass⟩ := KPZErgodicity.ergodic_tuple_classification_provider ι P W hW hrecall Z hZ B hB n
  exact ⟨S, ⟨hgraph, hmeas⟩, hclass⟩

/-- For thm:KPZinv-n.ii, the accepted Solk-n provider transfers the tuple classification through the exponential correspondence, retaining the unchanged M and its probability, noise, and Green equalities. -/
theorem canonical_ergodic_height_tuple_classification_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) :
    ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.noise = W ∧ M.green = Z ∧
      ∀ ν : Measure (HeightTuple n), IsProbabilityMeasure ν →
        is_ergodic_height_tuple_initial M ν →
        ∃ am ap : Fin n → ℝ, (∀ i, am i ≤ ap i) ∧
          (∀ᵐ h ∂ν, ∀ i, has_height_slopes (h i) (am i) (ap i)) ∧
          ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
            (∀ i, am i = ap i) ∧ ν = busemannHeightTupleLaw P.1 B am 0)
    := KPZErgodicity.ergodic_height_tuple_classification_provider ι P W hW hrecall Z hZ B hB n

/-- For thm:KPZinv-n.i, the accepted provider supplies stationarity and total ergodicity of the height tuple law. -/
theorem canonical_busemann_height_tuple_stationary_totally_ergodic_provider : type_of% (@KPZErgodicity.busemann_height_tuple_stationary_totally_ergodic_provider)
  := KPZErgodicity.busemann_height_tuple_stationary_totally_ergodic_provider

/-- For bb407, the accepted provider supplies the product-almost-sure static ratio limit for all representatives with a selected deterministic slope. -/
theorem canonical_stationary_scalar_static_ratio_limit_provider : type_of% (@KPZErgodicity.stationary_scalar_static_ratio_limit_provider)
  := KPZErgodicity.stationary_scalar_static_ratio_limit_provider

/-- For bb409, the accepted provider transfers the cut-law ratio limit to weak convergence on compact windows using one extension and cut law. -/
theorem canonical_stationary_scalar_extension_ratio_weak_limit_provider :
    type_of% (@KPZErgodicity.stationary_scalar_extension_ratio_weak_limit_provider)
  := KPZErgodicity.stationary_scalar_extension_ratio_weak_limit_provider

end KPZErgodicity.RealizationTransfer.Proofs
