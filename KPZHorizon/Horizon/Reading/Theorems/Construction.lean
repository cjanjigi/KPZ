module

public import KPZHorizon.Horizon.Reading.Definitions.Horizon
public import KPZHorizon.Horizon.Reading.Equivalence.Horizon

/-! # Finite laws, the horizon process and its symmetries

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
§2. Drifts are strictly ordered. The horizon is càdlàg in drift and continuous in space.

| Source | Lean |
| --- | --- |
| Lemma 2.5 | horizonMarginal_tendsto |
| Theorem 2.9 | horizonMarginal_queue_invariant |
| Proposition 2.10 | exists_unique_horizon_law |
| Proposition 2.10 | horizon_law_characterization |
| Theorem 2.11(i) | horizon_translation_invariance |
| Theorem 2.11(ii) | horizon_scaling_invariance |
| Theorem 2.11(iii) | horizon_drift_increment_stationarity |
| Theorem 2.11(iv) | horizon_reflection_invariance |
| Lemma 2.12 | scaled_increment_probability_tendsto_zero |
| Corollary 2.13 | horizon_drift_continuity_probability_lt_one |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- Lemma 2.5 (KH-E19). The finite law μ depends weakly continuously on inverse temperature and
the ordered drift vector. Admissibility holds eventually along each converging sequence. -/
theorem horizonMarginal_tendsto {k : ℕ} (β : PositiveTemperature) (lam : OrderedDrifts k)
    (βN : ℕ → ℝ) (lamN : ℕ → Fin k → ℝ)
    (hβ : Tendsto βN atTop (𝓝 β.1))
    (hlam : ∀ i : Fin k, Tendsto (fun N => lamN N i) atTop (𝓝 (lam.1 i)))
    (μN : ValidParameterIndices βN lamN → ProbabilityMeasure (Fin k → PinnedPath))
    (μ : ProbabilityMeasure (Fin k → PinnedPath))
    (hμN : ∀ N : ValidParameterIndices βN lamN,
      IsHorizonMarginal ⟨βN N.1, N.2.1⟩ ⟨lamN N.1, N.2.2⟩ (μN N))
    (hμ : IsHorizonMarginal β lam μ) :
    (∀ᶠ N in atTop, 0 < βN N ∧ StrictMono (lamN N)) ∧
      Tendsto (fun N => (μN N).map
        (fun Y => bundleProfiles (fun i => (Y i).1)))
        (Filter.comap (Subtype.val : ValidParameterIndices βN lamN → ℕ) atTop)
        (𝓝 (μ.map (fun Y => bundleProfiles (fun i => (Y i).1)))) :=
  Transfer.mu_weak_continuity_reading β lam βN lamN hβ hlam μN μ hμN hμ

/-- Theorem 2.9. With positive increasing drifts, a common zero-drift Brownian input preserves μ
under the queue update. The invariant measure on the chain state space projects to μ. -/
theorem horizonMarginal_queue_invariant (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) (hlampos : ∀ i, 0 < lam.1 i)
    (μ : Measure (Fin n → PinnedPath)) (hμ : IsHorizonMarginal β lam μ)
    (κ : Kernel (QueueChainState n) (QueueChainState n)) (hκ : IsQueueKernel β n κ) :
    ∃ μX : Measure (QueueChainState n), IsProbabilityMeasure μX ∧
      Measure.map Subtype.val μX = μ ∧ Kernel.Invariant κ μX :=
  Transfer.mu_queue_invariant_reading β lam hlampos μ hμ κ hκ

/-- Proposition 2.10. For each β the finite queue laws determine exactly one probability on the
space of càdlàg horizon paths. -/
theorem exists_unique_horizon_law (β : PositiveTemperature) :
    ∃! P : ProbabilityMeasure HorizonPath, IsHorizonLaw β P :=
  Transfer.kpz_horizon_law_exists_unique_reading β

/-- Proposition 2.10. Each fixed profile is Brownian with its prescribed drift. Pinning and
strict increment order hold simultaneously on a measurable full event. The projection
criterion characterizes the law. -/
theorem horizon_law_characterization (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    IsHorizonLaw β μ ∧
      (∀ l : ℝ, IsDriftedBrownianMotion
        (profileAt l) μ 1 l) ∧
      MeasurableSet horizonFullEvent ∧
      μ horizonFullEvent = 1 ∧
      ∀ P : ProbabilityMeasure HorizonPath,
        IsHorizonLaw β P ↔ (P : Measure HorizonPath) = μ :=
  Transfer.kpz_horizon_law_characterization_reading β μ hμ

/-- Theorem 2.11(i). Translation of space followed by pinning at the translated origin preserves
the law of the entire horizon. -/
theorem horizon_translation_invariance (β : PositiveTemperature) (a : ℝ)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    IdentDistrib (horizonReanchorFamily a) (fun F : HorizonPath => F.1)
      μ μ :=
  Transfer.horizon_translation_invariance_reading β a μ hμ

/-- Theorem 2.11(ii). Brownian scaling and the addition of a common linear drift replace β by βγ
and reindex λ by γλ + α. -/
theorem horizon_scaling_invariance (β γ : PositiveTemperature) (α : ℝ)
    (μ ν : Measure HorizonPath) (hμ : IsHorizonLaw β μ)
    (hν : IsHorizonLaw (temperatureProduct β γ) ν) :
    IdentDistrib (horizonScaledFamily γ α) (horizonReindexedFamily γ α)
      μ ν :=
  Transfer.horizon_scaling_invariance_reading β γ α μ ν hμ hν

/-- Theorem 2.11(iii). Adding a common constant to all drifts preserves the joint law of the
successive differences of horizon profiles. -/
theorem horizon_drift_increment_stationarity (β : PositiveTemperature) (n : ℕ)
    (lam : OrderedDrifts (n + 1)) (lstar : ℝ)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    IdentDistrib (horizonDriftIncrements lam.1)
      (horizonDriftIncrements (fun i => lam.1 i + lstar))
      μ μ :=
  Transfer.horizon_drift_increment_stationarity_reading β n lam lstar μ hμ

/-- Theorem 2.11(iv). Reflection in space and reversal of drift preserve the law when the
reflected index uses the left limit at −λ (KH-E23). -/
theorem horizon_reflection_invariance (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    IdentDistrib horizonReflectedFamily (fun F : HorizonPath => F.1) μ μ :=
  Transfer.horizon_reflection_invariance_reading β μ hμ

/-- Lemma 2.12. For a continuous increasing process with stationary increments and integrable
unit increment, n times the probability of an increment above ε on an interval of length 1/n
tends to zero. -/
theorem scaled_increment_probability_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (hX : ∀ t : ℝ, Measurable (X t))
    (hstat : HasStationaryIncrements X P)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun t : ℝ => X t ω))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ => X t ω))
    (hint : Integrable (fun ω => X 1 ω - X 0 ω) P)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) *
      P.real (incrementExceedanceEvent X 0 (((n : ℕ) : ℝ)⁻¹) ε))
      atTop (𝓝 0) :=
  Transfer.scaled_increment_probability_tendsto_zero_reading P X hX hstat hmono hcont hint ε hε

/-- Corollary 2.13. At each fixed nonzero spatial coordinate the probability of continuity in
the drift variable is strictly less than one (KH-E24). -/
theorem horizon_drift_continuity_probability_lt_one
    (y : ℝ) (hy : y ≠ 0) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    μ (horizonDriftContinuityEvent y) < 1 :=
  Transfer.horizon_drift_continuity_probability_lt_one_reading y hy β μ hμ

end

end KPZHorizon.Horizon.Reading
