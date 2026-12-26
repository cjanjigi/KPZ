module

public import KPZHorizon.Horizon.Reading.Definitions.Horizon
public import KPZHorizon.Frozen.Horizon.KpzHorizonLawExistsUnique

/-! # Identification with the frozen statements

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
§2. Both iterations of the departure map stop at a single path.
Their common recursion determines the finite laws and hence the horizon law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading.Transfer

noncomputable section

/-- The negative half-line contains a whole tail at −∞, as used in §2 and Theorem 3.2. -/
theorem negativeInfinity_map_eq :
    Filter.map (Subtype.val : NegativeReal → ℝ) negativeInfinity = atBot := by
  -- Every real below zero is in the range of the inclusion.
  apply Filter.map_comap_of_mem
  exact (eventually_lt_atBot (0 : ℝ)).mono fun x hx => ⟨⟨x, hx⟩, rfl⟩

/-- The left slope in §2 only uses the profile at negative arguments. -/
theorem leftSlope_eq : HasLeftSlope = PathLaws.Queues.has_left_slope := by
  funext f a
  -- Restriction to the negative half-line leaves the limit unchanged.
  exact propext (show Tendsto ((fun x : ℝ => f x / x) ∘ (Subtype.val : NegativeReal → ℝ))
    negativeInfinity (𝓝 a) ↔ _ by
      rw [← tendsto_map'_iff, negativeInfinity_map_eq]
      rfl)

/-- The queue's positive slope gap at −∞ is unchanged by this restriction (KH-E15). -/
theorem queueSlopes_eq : HasQueueSlopes = PathLaws.Queues.queue_domain := by
  funext B Y
  -- The liminf depends only on the image filter of the quotient.
  have heq (f : ℝ → EReal) : liminf (f ∘ Subtype.val) negativeInfinity = liminf f atBot := by
    rw [liminf, liminf, ← map_map, negativeInfinity_map_eq]
  exact congrArg (fun x : EReal => 0 < x)
    (heq (fun x : ℝ => (((Y x - B x) / x : ℝ) : EReal)))

/-- The queue departure D uses the same admissible pairs and workload in §2.1. -/
theorem departure_eq : IsDeparture = PathLaws.Queues.is_d := by
  -- Identify the slope condition in the input subtype before evaluating the workload.
  funext β B Y D
  unfold IsDeparture departure workload queueIntegral QueueInput
  rw [queueSlopes_eq]
  rfl

/-- Equation `FY500`. Both departure maps take one more queue after the same tail. -/
private theorem iteratedDeparture_eq (β : PositiveTemperature) :
    IsIteratedDeparture β = PathLaws.Queues.is_d_iterate β := by
  funext n Y η
  -- Strip the first line until the tuple consists of one path.
  induction n generalizing η with
  | zero => rw [IsIteratedDeparture, PathLaws.Queues.is_d_iterate]
  | succ n ih =>
    rw [IsIteratedDeparture, PathLaws.Queues.is_d_iterate]
    apply congrArg Exists
    funext Z
    rw [ih]
    rw [departure_eq]

/-- Proposition 2.10(ii). The simplex transform is the vector of prefix departures. -/
private theorem transform_eq (β : PositiveTemperature) {n : ℕ} :
    IsQueueTransform β (n := n) = KPZHorizon.is_script_d β := by
  exact congrArg (fun f => fun (Y η : Fin n → PinnedPath) =>
    ∀ i : Fin n, f i.1 (pathPrefix Y i) (η i)) (iteratedDeparture_eq β)

/-- Proposition 2.10(ii). The pushforward defining μ uses this same transform. -/
theorem marginal_eq (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n)
    (μ : Measure (Fin n → PinnedPath)) :
    IsHorizonMarginal β lam μ = KPZHorizon.is_mu β lam μ := by
  -- The slope restrictions give the same input and output subtypes.
  unfold IsHorizonMarginal realInputs realOutputs orderedOutputs independentInputs
  rw [leftSlope_eq]
  rw [transform_eq]
  rfl

/-- Proposition 2.10(ii). Every finite projection is prescribed by the same marginal. -/
theorem law_eq (β : PositiveTemperature) (μ : Measure HorizonPath) :
    IsHorizonLaw β μ = KPZHorizon.is_kpz_horizon_law β μ := by
  have h : @IsHorizonMarginal β = @KPZHorizon.is_mu β := by
    funext n lam ν
    exact marginal_eq β lam ν
  exact congrArg (fun M : ∀ {n : ℕ}, OrderedDrifts n → Measure (Fin n → PinnedPath) → Prop =>
    IsProbabilityMeasure μ ∧ ∀ (n : ℕ) (lam : OrderedDrifts n),
      ∃ ν : Measure (Fin n → PinnedPath), M lam ν ∧
        μ.map (profileProjection lam.1) =
          ν.map (fun Y => bundleProfiles (fun i => (Y i).1))) h

end

end KPZHorizon.Horizon.Reading.Transfer
