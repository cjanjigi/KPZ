module

public import KPZHorizon.Frozen.SHE.BusemannHorizon.SheBusemannHorizonProfiles
public import KPZHorizon.Frozen.SHE.BusemannHorizon.HorizonHeightScaledPath
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZHorizon.SHE.BusemannHorizonPathLawWired
public import Mathlib.Probability.IdentDistrib

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

open KPZErgodicity

/-- H `cor:SHEBuse=KPZH`: the ordered finite-tuple identification, obtained
from SHE invariance and positive-density uniqueness (KH-E34), the càdlàg
upgrade on a common event (KH-E55), and path-law determination are packaged
by `identDistrib_busemann_horizon_readout`. Scale that readout to obtain the
paper's height and direction normalization. -/
theorem she_busemann_horizon_law_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (β : PathLaws.Queues.PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    ∀ B : HermiteSobolev.HDual → SignedCocycle,
      is_original_noise_busemann P.1 W Z B →
        ∃ U : HermiteSobolev.HDual → HorizonPath,
          @Measurable _ _ (HermiteSobolev.completedSigma P.1) inferInstance U ∧
          (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
            (U ω).1 = sheBusemannHorizonProfiles β (B ω)) ∧
          @IdentDistrib HermiteSobolev.HDual HorizonPath HorizonPath
            (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
            U (horizonHeightScaledPath β) (HermiteSobolev.completedMeasure P.1) μ := by
  intro B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  -- The càdlàg readout has the plus profiles and the unscaled horizon law.
  obtain ⟨V, hVmeas, hVprofiles, hVlaw⟩ :=
    identDistrib_busemann_horizon_readout ι P W hW hrecall Z hZ B hB β μ hμ
  let U := fun ω => horizonHeightScaledPath β (V ω)
  -- The deterministic height scaling is measurable by coordinate evaluation.
  have hTmeas : Measurable (horizonHeightScaledPath β) := by
    apply (PathLaws.Cadlag.measurable_iff_eval_provider (horizonHeightScaledPath β)).2
    intro l
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact measurable_const.mul ((ContinuousMap.measurable_eval x).comp
      (PathLaws.Cadlag.measurable_eval_provider l))
  have hUmeas : @Measurable _ _ (HermiteSobolev.completedSigma P.1) inferInstance U := by
    exact hTmeas.comp hVmeas
  refine ⟨U, hUmeas, ?_, ?_⟩
  -- On V's common event, βλ becomes λ/β under the β² dilation,
  -- and the height factor β cancels the division by β.
  · filter_upwards [hVprofiles] with ω hω
    funext lam
    apply ContinuousMap.ext
    intro x
    change β.1 * (V ω).1 lam x =
      (sheBusemannHorizonProfiles β (B ω) lam) x
    rw [hω lam x |>.1]
    simp only [sheBusemannHorizonProfiles, sheBusemannSpatialProfile,
      sheScaledBusemann, ContinuousMap.coe_mk]
    have hdir : β.1 * lam / β.1 ^ 2 = lam / β.1 := by
      field_simp [β.2.ne']
    rw [hdir]
    field_simp [β.2.ne']
    simp only [mul_zero]
  -- Push the identified path law through the same measurable scaling map.
  · simpa only [U, Function.comp_def, Function.id_def] using hVlaw.comp hTmeas

end KPZHorizon

end
