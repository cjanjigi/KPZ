module
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericLowerSpeedCutoff
public import Mathlib.MeasureTheory.Integral.Indicator
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPathTail
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericUpperSpeedEvent
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericSpeedEventsTailMeasurable
@[expose] public section
namespace KPZErgodicity
open MeasureTheory Filter
open scoped ENNReal Topology
private theorem cutoff_eventually (lam eps : ℝ) (heps : 0 < eps) (X : C(ℝ, ℝ))
    (hX : X ∈ genericLowerSpeedEvent lam) :
    ∀ᶠ r : ℝ in atBot, X r ≤ -(lam + eps) * r := by
  -- A positive gap below the liminf gives the eventual path bound.
  have hlt : ((-(lam + eps) : ℝ) : EReal) < genericSpeedLiminf X := by
    apply lt_of_lt_of_le _ hX
    exact_mod_cast (show -(lam + eps) < -lam by linarith)
  have he := eventually_lt_of_lt_liminf hlt
  change ∀ᶠ r in Filter.comap Subtype.val atBot,
    ((-(lam + eps) : ℝ) : EReal) < ((X r.1 / r.1 : ℝ) : EReal) at he
  have hs := Filter.eventually_comap.1 he
  rcases mem_atBot_sets.1 hs with ⟨b, hb⟩
  filter_upwards [eventually_le_atBot (min b (-1))] with r hr
  have hrneg : r < 0 := by linarith [min_le_right b (-1)]
  let t : BackwardPolymerTime 0 := ⟨r, le_of_lt hrneg, hrneg⟩
  have ht := hb r (le_trans hr (min_le_left b (-1))) t rfl
  have hreal : -(lam + eps) < X r / r := by exact_mod_cast ht
  have := (lt_div_iff_of_neg hrneg).1 hreal
  linarith
/-- Following the KE58 repair to `M7800`, bounded convergence recovers the full
lower-speed-event probability from deterministic-time cutoffs at fixed positive
`eps`, assuming `generic_speed_events_tail_measurable_provider` from
`KM-PROVE-MAIN-SPEED-TAIL-MEAS`. -/
theorem generic_speed_cutoff_probability_limit_provider_of_deps
    (h_generic_speed_events_tail_measurable_provider : ∀ lam : ℝ, @MeasurableSet _ genericPathTail (genericLowerSpeedEvent lam) ∧
    @MeasurableSet _ genericPathTail (genericUpperSpeedEvent lam))
    (Q : ProbabilityMeasure C(ℝ, ℝ)) (lam : ℝ) (eps : ℚ) (heps : 0 < eps) :
    Tendsto (fun r : ℝ => Q.toMeasure.real (genericLowerSpeedCutoff lam (eps : ℝ) r))
      atBot (𝓝 (Q.toMeasure.real (genericLowerSpeedEvent lam))) := by
  -- A past restriction is measurable, so its tail subspace is measurable.
  have hpast : genericPathPast (-1) ≤ (inferInstance : MeasurableSpace C(ℝ, ℝ)) := by
    apply Measurable.comap_le
    exact Measurable.of_eval fun u => ContinuousMap.measurable_eval u.1
  have htail : genericPathTail ≤ (inferInstance : MeasurableSpace C(ℝ, ℝ)) :=
    (iInf_le _ (⟨-1, by norm_num⟩ : {r : ℝ // r < 0})).trans hpast
  have hm : MeasurableSet (genericLowerSpeedEvent lam) := htail _ (h_generic_speed_events_tail_measurable_provider lam).1
  have hcut (r : ℝ) : MeasurableSet (genericLowerSpeedCutoff lam (eps : ℝ) r) :=
    hm.inter (measurableSet_le (ContinuousMap.measurable_eval r) measurable_const)
  have hp : (0 : ℝ) < eps := by exact_mod_cast heps
  -- Cutoff membership eventually agrees with membership in the lower event.
  have hpoint (X : C(ℝ, ℝ)) : ∀ᶠ r : ℝ in atBot,
      X ∈ genericLowerSpeedCutoff lam (eps : ℝ) r ↔ X ∈ genericLowerSpeedEvent lam := by
    by_cases hx : X ∈ genericLowerSpeedEvent lam
    · filter_upwards [show ∀ᶠ r : ℝ in atBot, X r ≤ -(lam + (eps : ℝ)) * r from by
        exact cutoff_eventually lam (eps : ℝ) hp X hx] with r hr
      exact ⟨fun _ => hx, fun _ => ⟨hx, hr⟩⟩
    · exact Filter.Eventually.of_forall (fun r => by simp [genericLowerSpeedCutoff, hx])
  -- Bounded convergence gives convergence of the cutoff probabilities.
  have ht := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atBot Q.toMeasure hcut hpoint
  exact (ENNReal.tendsto_toReal (measure_ne_top Q.toMeasure _)).comp ht
/-- Following the KE58 repair of `M7800`, bounded convergence recovers the full
lower-speed-event probability from deterministic-time cutoffs at fixed positive
`eps` as `r` tends to minus infinity. This uses the tail-measurability result
`generic_speed_events_tail_measurable_provider` from `KM-PROVE-MAIN-SPEED-TAIL-MEAS`. -/
theorem generic_speed_cutoff_probability_limit_provider
    (Q : ProbabilityMeasure C(ℝ, ℝ)) (lam : ℝ) (eps : ℚ) (heps : 0 < eps) :
    Tendsto (fun r : ℝ => Q.toMeasure.real (genericLowerSpeedCutoff lam (eps : ℝ) r))
      atBot (𝓝 (Q.toMeasure.real (genericLowerSpeedEvent lam))) := by
  exact generic_speed_cutoff_probability_limit_provider_of_deps
    generic_speed_events_tail_measurable_provider Q lam eps heps

end KPZErgodicity

end
