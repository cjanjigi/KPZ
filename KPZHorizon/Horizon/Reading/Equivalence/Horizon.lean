module

public import KPZHorizon.Horizon.Reading.Equivalence.Queues
public import KPZHorizon.Frozen.FiniteLawContinuity.MuWeakContinuity
public import KPZHorizon.Frozen.QueueChain.MuQueueInvariant
public import KPZHorizon.Frozen.Horizon.KpzHorizonLawExistsUnique
public import KPZHorizon.Frozen.Horizon.KpzHorizonLawCharacterization
public import KPZHorizon.Frozen.Horizon.HorizonTranslationInvariance
public import KPZHorizon.Frozen.Horizon.HorizonScalingInvariance
public import KPZHorizon.Frozen.Horizon.HorizonDriftIncrementStationarity
public import KPZHorizon.Frozen.HorizonReflection.HorizonReflectionInvariance
public import PathLaws.Frozen.KH.MonotoneIncrementCounts.ScaledIncrementProbabilityTendstoZero
public import KPZHorizon.Frozen.NoncontinuousDrift.HorizonDriftContinuityProbabilityLtOne

/-! # Identification with the frozen statements

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
The reading formulas use the same domains, measures and witnesses.
Each application checks the complete statement against its corresponding export.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading.Transfer

noncomputable section

/-- Lemma 2.5. Transport the frozen result to the horizon notation. -/
theorem mu_weak_continuity_reading {k : ℕ} (β : PositiveTemperature) (lam : OrderedDrifts k)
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
        (𝓝 (μ.map (fun Y => bundleProfiles (fun i => (Y i).1)))) := by
  -- Match each eventually admissible projection separately.
  simp only [marginal_eq] at hμN hμ
  exact KPZHorizon.mu_weak_continuity β lam βN lamN hβ hlam μN μ hμN hμ

/-- Theorem 2.9. Transport the frozen result to the horizon notation. -/
theorem mu_queue_invariant_reading (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) (hlampos : ∀ i, 0 < lam.1 i)
    (μ : Measure (Fin n → PinnedPath)) (hμ : IsHorizonMarginal β lam μ)
    (κ : Kernel (QueueChainState n) (QueueChainState n)) (hκ : IsQueueKernel β n κ) :
    ∃ μX : Measure (QueueChainState n), IsProbabilityMeasure μX ∧
      Measure.map Subtype.val μX = μ ∧ Kernel.Invariant κ μX := by
  -- Substitute the identified finite or path law in the input.
  simp only [marginal_eq] at hμ
  -- The same driver and state sets result from restricting the left limits.
  revert hκ κ
  unfold IsQueueKernel IsStandardDriverLaw ZeroSlopeDriver QueueChainState
    positiveOutputs orderedOutputs independentInputs IsQueueUpdate
  rw [leftSlope_eq, departure_eq]
  exact KPZHorizon.mu_queue_invariant β lam hlampos μ hμ

/-- Proposition 2.10. Transport the frozen result to the horizon notation. -/
theorem kpz_horizon_law_exists_unique_reading (β : PositiveTemperature) :
    ∃! P : ProbabilityMeasure HorizonPath, IsHorizonLaw β P := by
  -- Uniqueness ranges over the same probability measures.
  simp only [law_eq]
  exact KPZHorizon.kpz_horizon_law_exists_unique β

/-- Proposition 2.10. Transport the frozen result to the horizon notation. -/
theorem kpz_horizon_law_characterization_reading (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    IsHorizonLaw β μ ∧
      (∀ l : ℝ, IsDriftedBrownianMotion
        (profileAt l) μ 1 l) ∧
      MeasurableSet horizonFullEvent ∧
      μ horizonFullEvent = 1 ∧
      ∀ P : ProbabilityMeasure HorizonPath,
        IsHorizonLaw β P ↔ (P : Measure HorizonPath) = μ := by
  -- Replace both occurrences of the projection condition.
  simp only [law_eq] at hμ ⊢
  exact KPZHorizon.kpz_horizon_law_characterization β μ hμ

/-- Theorem 2.11(i). Transport the frozen result to the horizon notation. -/
theorem horizon_translation_invariance_reading (β : PositiveTemperature) (a : ℝ)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    IdentDistrib (horizonReanchorFamily a) (fun F : HorizonPath => F.1)
      μ μ := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hμ
  exact KPZHorizon.horizon_translation_invariance β a μ hμ

/-- Theorem 2.11(ii). Transport the frozen result to the horizon notation. -/
theorem horizon_scaling_invariance_reading (β γ : PositiveTemperature) (α : ℝ)
    (μ ν : Measure HorizonPath) (hμ : IsHorizonLaw β μ)
    (hν : IsHorizonLaw (temperatureProduct β γ) ν) :
    IdentDistrib (horizonScaledFamily γ α) (horizonReindexedFamily γ α)
      μ ν := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hμ hν
  exact KPZHorizon.horizon_scaling_invariance β γ α μ ν hμ hν

/-- Theorem 2.11(iii). Transport the frozen result to the horizon notation. -/
theorem horizon_drift_increment_stationarity_reading (β : PositiveTemperature) (n : ℕ)
    (lam : OrderedDrifts (n + 1)) (lstar : ℝ)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    IdentDistrib (horizonDriftIncrements lam.1)
      (horizonDriftIncrements (fun i => lam.1 i + lstar))
      μ μ := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hμ
  exact KPZHorizon.horizon_drift_increment_stationarity β n lam lstar μ hμ

/-- Theorem 2.11(iv). Transport the frozen result to the horizon notation. -/
theorem horizon_reflection_invariance_reading (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    IdentDistrib horizonReflectedFamily (fun F : HorizonPath => F.1) μ μ := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hμ
  exact KPZHorizon.horizon_reflection_invariance β μ hμ

/-- Lemma 2.12. Transport the frozen result to the horizon notation. -/
theorem scaled_increment_probability_tendsto_zero_reading
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (hX : ∀ t : ℝ, Measurable (X t))
    (hstat : HasStationaryIncrements X P)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun t : ℝ => X t ω))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ => X t ω))
    (hint : Integrable (fun ω => X 1 ω - X 0 ω) P)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) *
      P.real (incrementExceedanceEvent X 0 (((n : ℕ) : ℝ)⁻¹) ε))
      atTop (𝓝 0) := PathLaws.Monotone.scaled_increment_probability_tendsto_zero P X hX hstat
        hmono hcont hint ε hε

/-- Corollary 2.13. Transport the frozen result to the horizon notation. -/
theorem horizon_drift_continuity_probability_lt_one_reading
    (y : ℝ) (hy : y ≠ 0) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : IsHorizonLaw β μ) :
    μ (horizonDriftContinuityEvent y) < 1 := by
  -- Substitute the identified finite or path law in the input.
  simp only [law_eq] at hμ
  exact KPZHorizon.horizon_drift_continuity_probability_lt_one y hy β μ hμ

end

end KPZHorizon.Horizon.Reading.Transfer
