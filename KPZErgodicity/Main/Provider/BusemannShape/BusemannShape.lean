module

public import KPZErgodicity.Main.GreenReconstruction.OriginalBusemannPointTransfer
public import KPZErgodicity.Main.Provider.CocycleShape.ExtendedCocycleShape

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The original-noise Busemann cocycle has the fixed-slope expanding-box shape
of `thm:b-shape`. -/
theorem busemann_shape_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∃ heq : lam ∈ equalSignDomain (B ω), ∀ C : ℝ, 0 < C →
        Tendsto (cocycleExpandingBoxError
          (unsignedBusemann (B ω) ⟨lam, heq⟩) lam C) atTop (𝓝 0) := by
  classical
  let : Countable rationalBusemannSlopes :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense rationalBusemannSlopes := Rat.denseRange_cast
  -- Construct one extension agreeing with the supplied original field.
  obtain ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, _, heq⟩ :=
    original_busemann_point_extension ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure BM := hBMprob
  let : IsProbabilityMeasure ν := hν
  -- Take the extended shape event and field equality on the same fiber.
  have hshape := extended_cocycle_shape_provider ι P W hW hrecall Z hZ BM hBM
    rationalBusemannSlopes hdense ν hces F hF lam
  have hjoint := hshape.and heq
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ hjoint
  filter_upwards [hdesc] with ω hω
  obtain ⟨c, ⟨hs, he⟩, hf⟩ := hω
  change F (ω, c) = B ω at hf
  -- Rebase the equal-sign witness before quantifying over box radii.
  have hs' : lam ∈ equalSignDomain (B ω) := hf ▸ hs
  refine ⟨hs', ?_⟩
  simpa only [unsignedBusemann, hf] using he

end KPZErgodicity
end
