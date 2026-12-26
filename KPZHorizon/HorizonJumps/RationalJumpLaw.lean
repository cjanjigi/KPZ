module

public import KPZHorizon.HorizonAux
public import KPZHorizon.Frozen.HorizonJumps.HorizonRationalJumpEvent
public import KPZHorizon.Frozen.Horizon.HorizonFullEvent
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import KPZHorizon.Provider.HorizonJumps.MeasurableSetHorizonRationalJumps
public import KPZHorizon.Horizon
public import Mathlib.Probability.IdentDistrib

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues KPZErgodicity
open scoped Topology

namespace KPZHorizon

/-- H `thm:jumps_every_edge`: the rational-edge event has full probability,
assuming MODEL (KH-PROVE-LAST-MODEL), IDENTIFY (KH-PROVE-LAST-IDENTIFY),
EXCEPTIONAL (KH-PROVE-LAST-EXCEPTIONAL), EDGE (KH-PROVE-LAST-EDGE), and
NONEMPTY (KH-PROVE-LAST-NONEMPTY). -/
theorem horizon_rational_jumps_probability_one_of_deps
    (h_exists_canonical_horizon_busemann : ∃ (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
      (_R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (B : HermiteSobolev.HDual → SignedCocycle),
      GreensCDRP.IsWhiteNoise P.1 W ∧
      (∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω) ∧
      GreensCDRP.IsNormalizedGreenField P.1 W Z ∧
      is_original_noise_busemann P.1 W Z B)
    (h_identDistrib_busemann_horizon_readout : ∀
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (_hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (_hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) (μ : Measure HorizonPath) (_hμ : is_kpz_horizon_law β μ),
    ∃ V : HermiteSobolev.HDual → HorizonPath,
      @Measurable _ _ (HermiteSobolev.completedSigma P.1) inferInstance V ∧
      (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ l x : ℝ,
        (V ω).1 l x = B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1 ∧
        horizonLeftProfile (V ω) l x =
          B ω (l / β.1) .minus ((0, 0), (0, β.1 ^ 2 * x)) / β.1) ∧
      @IdentDistrib HermiteSobolev.HDual HorizonPath HorizonPath
        (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
        V (fun F : HorizonPath => F) (HermiteSobolev.completedMeasure P.1) μ)
    (h_busemann_exceptional_empty_or_countable_dense_ae : ∀
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (_R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (_hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (_hB : is_original_noise_busemann P.1 W Z B),
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, exceptionalSlopes (B ω) = ∅) ∨
      (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        (exceptionalSlopes (B ω)).Countable ∧ Dense (exceptionalSlopes (B ω))))
    (h_busemann_horizon_edge_jump_sets : ∀
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (_hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (_hB : is_original_noise_busemann P.1 W Z B) (β : PositiveTemperature)
    (V : HermiteSobolev.HDual → HorizonPath)
    (_hV : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ l x : ℝ,
      (V ω).1 l x = B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1 ∧
      horizonLeftProfile (V ω) l x =
        B ω (l / β.1) .minus ((0, 0), (0, β.1 ^ 2 * x)) / β.1),
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ x y : ℝ, x ≠ y →
      PathLaws.Monotone.jumpSet (horizonEdgePath (V ω) x y) =
        (fun d : ℝ => β.1 * d) '' exceptionalSlopes (B ω))
    (h_busemann_exceptional_not_ae_empty_of_horizon_law : ∀
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (B : HermiteSobolev.HDual → SignedCocycle) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (_hμ : is_kpz_horizon_law β μ)
    (V : HermiteSobolev.HDual → HorizonPath)
    (_hLaw : @IdentDistrib HermiteSobolev.HDual HorizonPath HorizonPath
      (HermiteSobolev.completedSigma P) inferInstance inferInstance
      V (fun F : HorizonPath => F) (HermiteSobolev.completedMeasure P) μ)
    (_hEdge : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      horizonJumpSet (V ω) = (fun d : ℝ => β.1 * d) '' exceptionalSlopes (B ω)),
    ¬ (∀ᵐ ω ∂HermiteSobolev.completedMeasure P, exceptionalSlopes (B ω) = ∅))
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    μ (horizon_full_event ∩ horizonRationalJumpEvent) = 1 := by
  classical
  let : IsProbabilityMeasure μ := hμ.1
  -- Choose one canonical field and one readout with its full joint law.
  obtain ⟨ι, U, R, P, W, Z, B, hW, hrecall, hZ, hB⟩ :=
    h_exists_canonical_horizon_busemann
  obtain ⟨V, hVm, hV, hLaw⟩ :=
    h_identDistrib_busemann_horizon_readout ι P W hW hrecall Z hZ B hB β μ hμ
  let : IsProbabilityMeasure P.1 := P.2.1
  have hEdge := h_busemann_horizon_edge_jump_sets ι P W hW hrecall Z hZ B hB β V hV
  have hUnit : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      horizonJumpSet (V ω) = (fun d : ℝ => β.1 * d) '' exceptionalSlopes (B ω) := by
    filter_upwards [hEdge] with ω hω
    exact hω 0 1 (by norm_num)
  -- Nonemptiness rules out the empty branch of the dichotomy.
  have hne := h_busemann_exceptional_not_ae_empty_of_horizon_law P.1 B β μ hμ V hLaw hUnit
  have hdense := (h_busemann_exceptional_empty_or_countable_dense_ae
    ι U R P W hW hrecall Z hZ B hB).resolve_left hne
  -- Pull back the common full event through the readout law.
  have hchar := kpz_horizon_law_characterization_provider β μ hμ
  have hfull : ∀ᵐ F ∂μ, F ∈ horizon_full_event :=
    (mem_ae_iff_prob_eq_one hchar.2.2.1).mpr hchar.2.2.2.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  have hmap : Measure.map V (HermiteSobolev.completedMeasure P.1) = μ := by
    simpa using hLaw.map_eq
  have hfullV : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, V ω ∈ horizon_full_event := by
    rw [← hmap] at hfull
    exact (ae_map_iff hVm.aemeasurable measurableSet_horizon_full_event).mp hfull
  have htarget : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      V ω ∈ horizon_full_event ∩ horizonRationalJumpEvent := by
    filter_upwards [hfullV, hEdge, hUnit, hdense] with ω hf he hu hd
    have hsurj : Function.Surjective (fun d : ℝ => β.1 * d) := by
      intro x
      exact ⟨x / β.1, mul_div_cancel₀ x (ne_of_gt β.2)⟩
    have hdi : Dense ((fun d : ℝ => β.1 * d) '' exceptionalSlopes (B ω)) :=
      hsurj.denseRange.dense_image (continuous_const.mul continuous_id) hd.2
    have hjd : Dense (horizonJumpSet (V ω)) := hu ▸ hdi
    have hji : (horizonJumpSet (V ω)).Infinite := by
      intro hfin
      have hall : horizonJumpSet (V ω) = Set.univ := by
        rw [← hfin.isClosed.closure_eq, hjd.closure_eq]
      exact Set.infinite_univ (hall ▸ hfin)
    refine ⟨hf, ?_⟩
    change (horizonJumpSet (V ω)).Countable ∧ (horizonJumpSet (V ω)).Infinite ∧
      Dense (horizonJumpSet (V ω)) ∧ _
    refine ⟨hu ▸ hd.1.image _, hji, hjd, ?_⟩
    intro x y hxy
    rw [he (x : ℝ) (y : ℝ) (by exact_mod_cast ne_of_lt hxy), hu]
  -- Transfer the measurable event back to the horizon law.
  have hmeas := measurableSet_horizon_rational_jumps_provider
  have hae : ∀ᵐ F ∂μ, F ∈ horizon_full_event ∩ horizonRationalJumpEvent := by
    rw [← hmap]
    exact (ae_map_iff hVm.aemeasurable hmeas).mpr htarget
  exact (mem_ae_iff_prob_eq_one hmeas).mp hae

end KPZHorizon

end
