module

public import PathLaws.Frozen.KS.QueueLaw.NuThetaPushforward
import KPZErgodicity.Main.Green.BrownianStateInvariance
import KPZErgodicity.Main.State.QuotientReadouts

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology

private theorem muTheta_probability (ρ : ℝ) : IsProbabilityMeasure (muTheta ρ) := by
  -- Restrict the Brownian probability law to its full-measure profile domain.
  let Q := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose
  have hQ := (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose_spec
  let : IsProbabilityMeasure Q := hQ.1
  have hB := (isTwoSidedBrownianReal_iff_drift_one_zero_provider Q id).mpr hQ.2
  let D := Measure.comap (Subtype.val : brownianProfileDomain ρ → C(ℝ, ℝ)) Q
  have hd := measurableSet_brownian_profile_domain ρ
  have hfull := brownian_profile_domain_ae Q hB ρ
  let : IsProbabilityMeasure D :=
    (MeasurableEmbedding.subtype_coe hd).isProbabilityMeasure_comap
      (hfull.mono fun b hb => ⟨⟨b, hb⟩, rfl⟩)
  -- Normalization and the logarithmic readout preserve probability under their measurable maps.
  have hn := measurable_brownian_normalized_profile ρ
  have hl := exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable
  change IsProbabilityMeasure ((D.map _).map logDensityState)
  let : IsProbabilityMeasure (D.map _) := (hasLaw_map (P := D) hn.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  exact (hasLaw_map hl.aemeasurable).isProbabilityMeasure_iff.mp inferInstance

/-- Dunlap–Sørensen, `eq:alwaysinX0`: the queue law is a probability and gives full mass to 𝒳₀(θ). -/
theorem nuTheta_X0_provider (θ : Ioi (0 : ℝ)) :
    IsProbabilityMeasure (nuTheta θ) ∧ nuTheta θ (range (X0.toHeightPair (θ := θ))) = 1 := by
  let : IsProbabilityMeasure (muTheta (-θ.1)) := muTheta_probability _
  let : IsProbabilityMeasure (muTheta θ.1) := muTheta_probability _
  -- Transfer probability first through the input law and then through the queue law.
  obtain ⟨hin, hout⟩ := nuTheta_pushforward θ
  let : IsProbabilityMeasure (queueBrownianInput θ) := hin.isProbabilityMeasure
  have hp : IsProbabilityMeasure (nuTheta θ) := hout.isProbabilityMeasure_iff.mp inferInstance
  refine ⟨hp, ?_⟩
  let : IsProbabilityMeasure (nuTheta θ) := hp
  apply le_antisymm (by simpa using measure_mono (μ := nuTheta θ) (subset_univ (range (X0.toHeightPair (θ := θ)))))
  rw [← hout.map_eq]
  -- Every queue output lies in the range, including when that range is not measurable.
  have h := Measure.le_map_apply hout.aemeasurable (range (X0.toHeightPair (θ := θ)))
  have heq : (X0.toHeightPair ∘ queueD θ) ⁻¹' range (X0.toHeightPair (θ := θ)) = univ := by
    ext x
    simp only [mem_preimage, mem_range, mem_univ, iff_true, Function.comp_apply]
    exact ⟨queueD θ x, rfl⟩
  simpa [heq] using h

end PathLaws.KS

end
