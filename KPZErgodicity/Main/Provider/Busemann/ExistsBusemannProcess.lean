module

public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The original-noise Busemann process and its cut, fixed-direction, Brownian,
and common-event properties; this is the provider for `main:Bus`. -/
theorem exists_busemann_process_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HermiteSobolev.HDual → SignedCocycle,
      is_original_noise_busemann P.1 W Z B ∧
      (∀ T : ℝ, busemannPastSigma B T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma B T) (originalFutureNoise P.1 W T)
          (HermiteSobolev.completedMeasure P.1)) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        lam ∈ equalSignDomain (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign) (BM : Measure C(ℝ, ℝ)),
        PathLaws.is_two_sided_brownian_with_drift (fun f => f) BM 1 0 →
        @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
          (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
          (fun ω => signedSpatialIncrements (B ω) lam sig t)
          (fun f => brownianSpatialIncrements f lam)
          (HermiteSobolev.completedMeasure P.1) BM) ∧
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        (∀ (lam : ℝ) (sig : BusemannSign),
          Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => B ω lam sig q)) ∧
        (∀ t x y mu lam : ℝ, x < y → mu < lam →
          B ω mu .minus ((t,x),(t,y)) ≤ B ω mu .plus ((t,x),(t,y)) ∧
          B ω mu .plus ((t,x),(t,y)) ≤ B ω lam .minus ((t,x),(t,y)) ∧
          B ω lam .minus ((t,x),(t,y)) ≤ B ω lam .plus ((t,x),(t,y)) ∧
          B ω mu .plus ((t,y),(t,x)) ≤ B ω mu .minus ((t,y),(t,x)) ∧
          B ω lam .minus ((t,y),(t,x)) ≤ B ω mu .plus ((t,y),(t,x)) ∧
          B ω lam .plus ((t,y),(t,x)) ≤ B ω lam .minus ((t,y),(t,x))) ∧
        (∀ (lam : ℝ) (sig : BusemannSign) (r x s y t z : ℝ),
          B ω lam sig ((r,x),(s,y)) + B ω lam sig ((s,y),(t,z)) =
            B ω lam sig ((r,x),(t,z))) ∧
        (∀ (s x t y lam : ℝ) (sig : BusemannSign),
          Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[<] lam)
            (𝓝 (B ω lam .minus ((s,x),(t,y)))) ∧
          Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[>] lam)
            (𝓝 (B ω lam .plus ((s,x),(t,y))))) ∧
        ∀ (r t s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
          let g := signedRecoveryIntegrand (Z ω) (B ω lam sig) s x r t y hrt
          Integrable g ∧ 0 < ∫ w, g w ∧
          Real.exp (B ω lam sig ((s,x),(t,y))) = ∫ w, g w := by
  classical
  -- Choose one field with the original-noise characterization.
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι P W hW hrecall Z hZ
  -- Read the cut, fixed-direction, Brownian, and common-event clauses for that field.
  have hprops := original_busemann_properties_provider ι P W hW hrecall Z hZ B hB
  exact ⟨B, hB, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2⟩

end KPZErgodicity
end
