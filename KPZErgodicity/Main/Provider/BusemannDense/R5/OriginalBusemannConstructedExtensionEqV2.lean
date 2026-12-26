module

public import KPZErgodicity.Main.Provider.BusemannDense.R4.ExtendedBusemannEqOriginalAeV2
public import KPZErgodicity.Main.Provider.ExtendedPointLimit.ExtendedPointRatioLimit
public import KPZErgodicity.Main.Shape.CesaroAddedSlopeSignedIdentification

@[expose] public section

namespace KPZErgodicity
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The transfer in `cor:what->w` identifies every constructed law and signed extension. -/
theorem original_busemann_constructed_extension_eq_v2_provider
    (D : Set ℝ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann_v2 D P.1 W Z B)
    (BM : Measure C(ℝ, ℝ))
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun b => b) BM 1 0)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hν : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p) := by
  classical
  let : IsProbabilityMeasure BM := hBM.2.1.isGaussianProcess.isProbabilityMeasure
  let : Countable D := hB.2.1.to_subtype
  have hdense : Dense D := hB.2.2.1
  have hconstructed := hν
  obtain ⟨U, hr, hk, _, S, hprob, hS, hw⟩ := hν
  let : IsProbabilityMeasure ν := hprob
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hr 0) (hk 0) ν S hS (hw 0)
  -- Identify each supplied coordinate by inserting that same slope and projecting back.
  have hag (a : DenseSlopeIndex D) : ∀ᵐ p ∂extendedProbability ν,
      F p a.1 .minus = extendedBusemann p a ∧ F p a.1 .plus = extendedBusemann p a := by
    obtain ⟨_, _, _, _, _, _, _, μ, _, _, _, _, _, _, _, hμ, hmap⟩ :=
      exists_cesaro_limit_law_enlarged_slope ι P W hW Z hZ BM hBM D hB.2.1 hdense a.1 ν hconstructed
    have hid := cesaro_added_slope_signed_identification ι P W hW Z hZ BM hBM D hdense a.1 ν μ hmap hconstructed hμ F hF
    have hp := completed_enlarged_slope_projection D a.1 ν μ hmap
    have hraw : Measurable (fun p : ExtendedSpace HermiteSobolev.HDual D => extendedBusemann p a) := (measurable_pi_apply a).comp measurable_snd
    have hc0 := hraw.nullMeasurable (μ := ν)
    have hc := hc0.measurable'
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    have hFm := measurable_cesaro_signed_of_dense_limits D hdense ν F hF
    have hm (sig : BusemannSign) : Measurable (fun p => F p a.1 sig) := by
      have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
          (fun b : SignedCocycle => b a.1 sig) :=
        Measurable.of_comap_le (le_iSup_of_le a.1 (le_iSup_of_le sig le_rfl))
      exact hev.comp hFm
    have he : MeasurableSet {p : ExtendedSpace HermiteSobolev.HDual D |
        F p a.1 .minus = extendedBusemann p a ∧ F p a.1 .plus = extendedBusemann p a} :=
      (measurableSet_eq_fun (hm .minus) hc).inter (measurableSet_eq_fun (hm .plus) hc)
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual (insert a.1 D)) := extendedSigma μ
    rw [← hp.map_eq]
    apply (ae_map_iff hp.measurable.aemeasurable he).2
    filter_upwards [hid] with p hp'
    exact ⟨hp' .minus, hp' .plus⟩
  -- Apply the point-limit certificate and the identification theorem.
  have hpoint := extended_point_ratio_limit_provider ι P W hW hrecall Z hZ BM hBM D hdense ν hconstructed F hF
  exact extended_busemann_eq_original_ae_v2_provider D P.1 W Z B hB ν hbase F hF hag hpoint

end KPZErgodicity
end
