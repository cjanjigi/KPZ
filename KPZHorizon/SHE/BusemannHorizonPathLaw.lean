module

public import KPZHorizon.Horizon
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import PathLaws.Measure.FiniteEvaluationExt

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues KPZErgodicity
open scoped Topology

namespace KPZHorizon

/-- H `cor:SHEBuse=KPZH`, KH-E34/E55: the realization from
`exists_busemann_horizon_readout` (KH-PROVE-LAST-CADLAG) has the horizon law
using `busemann_horizon_finite_height_law` (KH-PROVE-LAST-FINITE-LAW). -/
theorem identDistrib_busemann_horizon_readout_of_deps
    (h_exists_busemann_horizon_readout :
      ∀ (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (_hB : is_original_noise_busemann P W Z B) (β : PositiveTemperature),
        ∃ V : HermiteSobolev.HDual → HorizonPath,
          @Measurable _ _ (HermiteSobolev.completedSigma P) inferInstance V ∧
          (∀ᵐ ω ∂HermiteSobolev.completedMeasure P, ∀ l x : ℝ,
            (V ω).1 l x = B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1 ∧
            horizonLeftProfile (V ω) l x =
              B ω (l / β.1) .minus ((0, 0), (0, β.1 ^ 2 * x)) / β.1))
    (h_busemann_horizon_finite_height_law :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (_hW : GreensCDRP.IsWhiteNoise P.1 W)
        (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (_hB : is_original_noise_busemann P.1 W Z B)
        (β : PositiveTemperature) (μ : Measure HorizonPath) (_hμ : is_kpz_horizon_law β μ)
        (k : ℕ) (lam : OrderedDrifts k) (m : ℕ) (y : Fin m → ℝ),
        @IdentDistrib HermiteSobolev.HDual HorizonPath (Fin k → Fin m → ℝ)
          (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
          (fun ω i j => B ω (lam.1 i / β.1) .plus
            ((0, 0), (0, β.1 ^ 2 * y j)) / β.1)
          (fun F i j => F.1 (lam.1 i) (y j))
          (HermiteSobolev.completedMeasure P.1) μ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    ∃ V : HermiteSobolev.HDual → HorizonPath,
      @Measurable _ _ (HermiteSobolev.completedSigma P.1) inferInstance V ∧
      (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ l x : ℝ,
        (V ω).1 l x = B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1 ∧
        horizonLeftProfile (V ω) l x =
          B ω (l / β.1) .minus ((0, 0), (0, β.1 ^ 2 * x)) / β.1) ∧
      @IdentDistrib HermiteSobolev.HDual HorizonPath HorizonPath
        (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
        V (fun F : HorizonPath => F) (HermiteSobolev.completedMeasure P.1) μ := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  let : IsProbabilityMeasure μ := hμ.1
  -- Keep the same realization and both signed formulas.
  obtain ⟨V, hmV, hV⟩ := h_exists_busemann_horizon_readout P.1 W hW Z hZ B hB β
  refine ⟨V, hmV, hV, ?_⟩
  apply identDistrib_horizonPath_of_profiles _ _ V id hmV measurable_id
  apply identDistrib_of_ordered_tuples _ _ _ _ (measurable_horizon_profiles.comp hmV)
    measurable_horizon_profiles
  intro k lam
  let T := PathLaws.WholeLine.bundleProfiles (ι := Fin k)
  have hmT : Measurable T := PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable
  have htuple : IdentDistrib (fun ω i => (V ω).1 (lam.1 i))
      (fun F i => F.1 (lam.1 i)) (HermiteSobolev.completedMeasure P.1) μ := by
    -- Finite spatial evaluations determine the bundled continuous path law.
    have hbundled : IdentDistrib (fun ω => T (fun i => (V ω).1 (lam.1 i)))
        (fun F => T (fun i => F.1 (lam.1 i)))
        (HermiteSobolev.completedMeasure P.1) μ := by
      apply PathLaws.identDistrib_continuous_of_fin_eval
        (hmT.comp ((measurable_horizon_tuple lam.1).comp hmV)).aemeasurable
        (hmT.comp (measurable_horizon_tuple lam.1)).aemeasurable
      intro m y
      have h := h_busemann_horizon_finite_height_law ι P W hW hrecall Z hZ B hB β μ hμ k lam m y
      have he := h.comp (Measurable.of_eval fun j : Fin m =>
        Measurable.of_eval fun i : Fin k => (measurable_pi_apply j).comp (measurable_pi_apply i))
      apply (IdentDistrib.of_ae_eq he.aemeasurable_fst ?_).symm.trans he
      filter_upwards [hV] with ω hω
      funext j i
      exact (hω (lam.1 i) (y j)).1.symm
    have hu := hbundled.comp PathLaws.WholeLine.continuous_unbundleProfiles_provider.measurable
    simpa only [Function.comp_def, PathLaws.WholeLine.unbundleProfiles, T,
      PathLaws.WholeLine.bundleProfiles, Equiv.symm_apply_apply] using hu
  exact htuple

end KPZHorizon

end
