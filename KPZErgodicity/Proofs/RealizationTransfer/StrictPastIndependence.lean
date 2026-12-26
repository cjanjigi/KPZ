module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.FutureNoise
public import GreensCDRP.Noise.BandIndep
public import GreensCDRP.Noise.SigmaBasic

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory

/-- Strict past noise is independent of future noise (`Bproc.indep`). -/
theorem strict_past_indep_future {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W) (T : ℝ) :
    Indep (⨆ a : Set.Iio T, GreensCDRP.noiseSigma μ W ⊥ a.1 (EReal.bot_lt_coe a.1))
      (futureNoise μ W T) μ := by
  -- Each earlier band is independent of the future field.
  have hfuture (a : Set.Iio T) : futureNoise μ W T ≤
      GreensCDRP.noiseSigma μ W a.1 ⊤ (EReal.coe_lt_top a.1) :=
    iInf_le_of_le a.1 (iInf_le_of_le a.2 le_rfl)
  have hind (a : Set.Iio T) : Indep
      (GreensCDRP.noiseSigma μ W ⊥ a.1 (EReal.bot_lt_coe a.1))
      (futureNoise μ W T) μ :=
    indep_of_indep_of_le_right
      (GreensCDRP.indep_noiseSigma_noiseSigma_top μ W hW ⊥ a.1 (EReal.bot_lt_coe a.1))
      (hfuture a)
  have hband (a : Set.Iio T) :
      GreensCDRP.noiseSigma μ W ⊥ a.1 (EReal.bot_lt_coe a.1) ≤ ‹MeasurableSpace Ω› :=
    GreensCDRP.noiseSigma_le μ W hW.1 _ _ _
  have hfuture_le : futureNoise μ W T ≤ ‹MeasurableSpace Ω› := by
    let a : Set.Iio T := ⟨T - 1, by simp only [Set.mem_Iio]; linarith⟩
    exact (hfuture a).trans (GreensCDRP.noiseSigma_le μ W hW.1 _ _ _)
  -- The earlier bands are directed by the maximum of their cuts.
  have hdir : Directed (· ≤ ·) (fun a : Set.Iio T =>
      GreensCDRP.noiseSigma μ W ⊥ a.1 (EReal.bot_lt_coe a.1)) := by
    intro a b
    refine ⟨⟨max a.1 b.1, max_lt a.2 b.2⟩, ?_, ?_⟩
    · exact GreensCDRP.noiseSigma_mono μ W _ _ le_rfl
        (EReal.coe_le_coe_iff.mpr (le_max_left a.1 b.1))
    · exact GreensCDRP.noiseSigma_mono μ W _ _ le_rfl
        (EReal.coe_le_coe_iff.mpr (le_max_right a.1 b.1))
  exact indep_iSup_of_directed_le hind hband hfuture_le hdir

end KPZErgodicity.RealizationTransfer.Proofs
