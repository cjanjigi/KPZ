module

public import KPZHorizon.Frozen.SHE.Busemann.SheScaledBusemann
public import KPZHorizon.HorizonJumps.RationalJumpLawWired
public import KPZHorizon.Frozen.HorizonJumps.HorizonJumpsEveryEdge
public import KPZHorizon.HorizonExistence

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues KPZErgodicity
open scoped Topology

namespace KPZHorizon

private theorem scaled_exceptional (β : PositiveTemperature) (b : SignedCocycle) :
    exceptionalSlopes (sheScaledBusemann β b) =
      (fun d : ℝ => β.1 ^ 2 * d) '' exceptionalSlopes b := by
  have h2 : β.1 ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt β.2)
  have h4 : β.1 ^ 4 ≠ 0 := pow_ne_zero _ (ne_of_gt β.2)
  ext l
  change (∃ s x t y : ℝ, b (l / β.1 ^ 2) .minus
      ((β.1 ^ 4 * s, β.1 ^ 2 * x), (β.1 ^ 4 * t, β.1 ^ 2 * y)) ≠
      b (l / β.1 ^ 2) .plus
      ((β.1 ^ 4 * s, β.1 ^ 2 * x), (β.1 ^ 4 * t, β.1 ^ 2 * y))) ↔ _
  constructor
  -- Scaling coordinates forward and backward preserves every signed disagreement.
  · rintro ⟨s, x, t, y, h⟩
    exact ⟨l / β.1 ^ 2, ⟨β.1 ^ 4 * s, β.1 ^ 2 * x, β.1 ^ 4 * t, β.1 ^ 2 * y, h⟩,
      mul_div_cancel₀ l h2⟩
  · rintro ⟨d, ⟨s, x, t, y, h⟩, rfl⟩
    refine ⟨s / β.1 ^ 4, x / β.1 ^ 2, t / β.1 ^ 4, y / β.1 ^ 2, ?_⟩
    simpa only [mul_div_cancel_left₀ _ h2, mul_div_cancel₀ _ h2,
      mul_div_cancel₀ _ h4] using h

/-- H `thm:SHEjumps`, using `cor:SHEBuse=KPZH` and `thm:jumps_every_edge`
with the direction scaling of KH-E5: the exceptional set of the rescaled
Busemann family is almost surely countable and dense. -/
theorem she_busemann_dense_jumps_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (β : PathLaws.Queues.PositiveTemperature) :
    ∀ B : HermiteSobolev.HDual → SignedCocycle,
      is_original_noise_busemann P.1 W Z B →
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
          (exceptionalCountableDenseEvent (fun ω => sheScaledBusemann β (B ω))) ∧
        HermiteSobolev.completedMeasure P.1
          (exceptionalCountableDenseEvent (fun ω => sheScaledBusemann β (B ω))) = 1 := by
  intro B hB
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  let : μ.IsComplete := Measure.completion.isComplete P.1
  -- H `cor:SHEBuse=KPZH` gives one readout for the law and edge formulas.
  obtain ⟨ν₀, hν, _⟩ := kpz_horizon_law_exists_unique_provider β
  let ν : Measure HorizonPath := ν₀
  obtain ⟨V, hVm, hV, hLaw⟩ :=
    identDistrib_busemann_horizon_readout ι P W hW hrecall Z hZ B hB β ν hν
  have hEdge := busemann_horizon_edge_jump_sets ι P W hW hrecall Z hZ B hB β V hV
  -- H `thm:jumps_every_edge` supplies its sealed measurable full witness.
  obtain ⟨E, hEm, hE, hEjump⟩ := horizon_jumps_every_edge β ν hν
  have hfull : ∀ᵐ F ∂ν, F ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).mpr hE
  have hmap : Measure.map V μ = ν := by simpa [μ] using hLaw.map_eq
  have hread : ∀ᵐ ω ∂μ, V ω ∈ horizonJumpEvent := by
    rw [← hmap] at hfull
    filter_upwards [(ae_map_iff hVm.aemeasurable hEm).mp hfull] with ω hω
    exact hEjump _ hω
  -- The edge jump set and the rescaled exceptional set differ by a positive dilation.
  have hae : ∀ᵐ ω ∂μ, ω ∈ exceptionalCountableDenseEvent
      (fun ω => sheScaledBusemann β (B ω)) := by
    filter_upwards [hread, hEdge] with ω hr he
    have hedge := he 0 1 (by norm_num)
    change horizonJumpSet (V ω) = _ at hedge
    have hs : exceptionalSlopes (sheScaledBusemann β (B ω)) =
        (fun d : ℝ => β.1 * d) '' horizonJumpSet (V ω) := by
      rw [scaled_exceptional, hedge, Set.image_image]
      congr 1
      funext d
      ring
    have hsurj : Function.Surjective (fun d : ℝ => β.1 * d) := by
      intro x
      exact ⟨x / β.1, mul_div_cancel₀ x (ne_of_gt β.2)⟩
    change (exceptionalSlopes (sheScaledBusemann β (B ω))).Countable ∧
      Dense (exceptionalSlopes (sheScaledBusemann β (B ω)))
    rw [hs]
    exact ⟨hr.1.image _, hsurj.denseRange.dense_image
      (continuous_const.mul continuous_id) hr.2.2.1⟩
  -- Completeness makes the almost-sure event itself measurable.
  have hnull : μ (exceptionalCountableDenseEvent
      (fun ω => sheScaledBusemann β (B ω)))ᶜ = 0 := ae_iff.mp hae
  have hm : MeasurableSet (exceptionalCountableDenseEvent
      (fun ω => sheScaledBusemann β (B ω))) := by simpa using (measurableSet_of_null hnull).compl
  exact ⟨hm, (mem_ae_iff_prob_eq_one hm).mp hae⟩

end KPZHorizon
end
