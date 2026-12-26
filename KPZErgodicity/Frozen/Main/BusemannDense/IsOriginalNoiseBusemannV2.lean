module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsDenseGreenRatioLimitV2
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The original-noise signed family `B^{λ±}` of `cor:what->w`, reconstructed using
the nonempty countable dense set `D` (`U_dense` in `Omhat2`). -/
def is_original_noise_busemann_v2 (D : Set ℝ) (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) : Prop :=
  D.Nonempty ∧ D.Countable ∧ Dense D ∧
  @Measurable _ _ (HermiteSobolev.completedSigma P) signedCocycleSigma B ∧
  @Measurable _ _ (originalNoiseSigma P W) signedCocycleSigma B ∧
  (∃ F : CountableGreenReadout → SignedCocycle,
    @Measurable _ _ inferInstance signedCocycleSigma F ∧
    ∀ ω, B ω = F (countableGreenReadout (Z ω))) ∧
  ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
    (∀ lam : D, is_dense_green_ratio_limit_v2 (Z ω) lam.1 (B ω lam.1 .minus)) ∧
    ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      dense_signed_limit D (fun mu => B ω mu.1 .minus) lam sig q (B ω lam sig q)

end KPZErgodicity

end
