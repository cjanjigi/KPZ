module

public import KPZHorizon.HorizonJumps.Nonempty
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues KPZErgodicity

namespace KPZHorizon

/-- The positive-probability unit-edge jump in H `cor:SHEjumps`
rules out the almost-surely empty branch on a realization with the horizon law. -/
theorem busemann_exceptional_not_ae_empty_of_horizon_law
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (B : HermiteSobolev.HDual → SignedCocycle) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (V : HermiteSobolev.HDual → HorizonPath)
    (hLaw : @IdentDistrib HermiteSobolev.HDual HorizonPath HorizonPath
      (HermiteSobolev.completedSigma P) inferInstance inferInstance
      V (fun F : HorizonPath => F) (HermiteSobolev.completedMeasure P) μ)
    (hEdge : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      horizonJumpSet (V ω) = (fun d : ℝ => β.1 * d) '' exceptionalSlopes (B ω)) :
    ¬ (∀ᵐ ω ∂HermiteSobolev.completedMeasure P, exceptionalSlopes (B ω) = ∅) := by
  intro hempty
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  -- The edge identity makes the positive-mass event almost surely absent.
  have hnull : HermiteSobolev.completedMeasure P
      (V ⁻¹' (horizon_full_event ∩ {F | (horizonJumpSet F).Nonempty})) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hempty, hEdge] with ω hω hedge
    intro hmem
    have hjump : horizonJumpSet (V ω) = ∅ := by simpa [hω] using hedge
    have hn : (horizonJumpSet (V ω)).Nonempty := hmem.2
    rw [hjump] at hn
    exact Set.not_nonempty_empty hn
  -- Transfer the event through the law of the same realization.
  have htransfer := hLaw.measure_preimage_eq measurableSet_horizon_unit_edge_jumps_nonempty
  change HermiteSobolev.completedMeasure P
    (V ⁻¹' (horizon_full_event ∩ {F | (horizonJumpSet F).Nonempty})) =
      μ (horizon_full_event ∩ {F | (horizonJumpSet F).Nonempty}) at htransfer
  have hpos := horizon_unit_edge_jumps_nonempty_probability_pos β μ hμ
  rw [← htransfer, hnull] at hpos
  exact (lt_irrefl 0) hpos

end KPZHorizon

end
