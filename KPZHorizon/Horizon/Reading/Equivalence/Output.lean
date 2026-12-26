module

public import KPZHorizon.Horizon.Reading.Definitions.Horizon
public import KPZHorizon.Horizon.Reading.Equivalence.Queues
public import KPZHorizon.Frozen.Inputs.BurkeProductLaw
public import KPZHorizon.Frozen.BurkeCut.BurkeCutIndependence
public import KPZHorizon.Frozen.Multiline.MultilineInvariantDistribution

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

/-- Theorem A.1. R uses the same queue domain and the opposite workload correction to D. -/
private theorem residual_eq : IsResidual = PathLaws.Queues.is_r := by
  funext β B Y R
  -- Only the domain of the witness changes.
  unfold IsResidual residual workload queueIntegral QueueInput
  rw [queueSlopes_eq]
  rfl

/-- Theorem A.1. Q uses the same input pair and both finite past integrals. -/
private theorem workload_eq : IsWorkload = PathLaws.Queues.is_q := by
  funext β B Y Q
  -- Transfer the slope gap before comparing the path formulas.
  unfold IsWorkload workload queueIntegral QueueInput
  rw [queueSlopes_eq]
  rfl

/-- Theorem A.1. Transport the frozen result to the horizon notation. -/
theorem burke_product_law_reading
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y : Ω → PinnedPath)
    (hB : IsDriftedBrownianMotion (fun ω => (B ω).1) P 1 a)
    (hY : IsDriftedBrownianMotion (fun ω => (Y ω).1) P 1 b)
    (hInd : IndepFun B Y P) :
    ∃ R D : Ω → PinnedPath,
      (∀ᵐ ω ∂P, IsResidual β (B ω) (Y ω) (R ω) ∧ IsDeparture β (B ω) (Y ω) (D ω)) ∧
      IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P := by
  -- Read the queue domain on the negative half-line for each output.
  have h := KPZHorizon.burke_product_law
    P β a b hab B Y hB hY hInd
  simp only [residual_eq, departure_eq]
  exact h

/-- Theorem A.1. Transport the frozen result to the horizon notation. -/
theorem burke_cut_independence_reading
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y : Ω → PinnedPath)
    (hB : IsDriftedBrownianMotion (fun ω => (B ω).1) P 1 a)
    (hY : IsDriftedBrownianMotion (fun ω => (Y ω).1) P 1 b)
    (hInd : IndepFun B Y P) :
    ∃ (R D : Ω → PinnedPath) (Q : Ω → C(ℝ, ℝ)),
      (AEMeasurable R P ∧ AEMeasurable D P ∧ AEMeasurable Q P) ∧
      (∀ᵐ ω ∂P,
        IsResidual β (B ω) (Y ω) (R ω) ∧ IsDeparture β (B ω) (Y ω) (D ω) ∧
          IsWorkload β (B ω) (Y ω) (Q ω)) ∧
      ∀ y : ℝ, Indep (pastOutputIncrementSigma R D y) (futureWorkloadSigma Q y) P := by
  -- Read the queue domain on the negative half-line for each output.
  have h := KPZHorizon.burke_cut_independence
    P β a b hab B Y hB hY hInd
  simp only [residual_eq, workload_eq, departure_eq]
  exact h

/-- Theorem A.5. Transport the frozen result to the horizon notation. -/
theorem multiline_invariant_distribution_reading
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (n : ℕ) (hn : 0 < n)
    (a : ℝ) (lam : OrderedDrifts n)
    (hlampos : ∀ i, 0 < lam.1 i) (ha : a < lam.1 ⟨0, hn⟩)
    (ν : Measure (Fin n → PinnedPath)) (hν : IsBrownianInputLaw lam ν)
    (B : Ω → PinnedPath) (Y : Ω → (Fin n → PinnedPath))
    (hB : IsDriftedBrownianMotion (fun ω => (B ω).1) P 1 a)
    (hY : HasLaw Y ν P) (hInd : IndepFun B Y P) :
    ∃ (C : Ω → (Fin (n + 1) → PinnedPath))
      (Ybar : Ω → (Fin n → PinnedPath)),
      (∀ᵐ ω ∂P, IsMultilineUpdate β (B ω) (Y ω) (C ω) (Ybar ω)) ∧
        HasLaw Ybar ν P := by
  -- Read the queue domain on the negative half-line for each output.
  have h := KPZHorizon.multiline_invariant_distribution
    P β n hn a lam hlampos ha ν hν B Y hB hY hInd
  simp only [IsMultilineUpdate, residual_eq, departure_eq]
  exact h

end

end KPZHorizon.Horizon.Reading.Transfer
