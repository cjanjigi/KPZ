module

public import KPZHorizon.Horizon.Reading.Definitions.Horizon
public import KPZHorizon.Horizon.Reading.Equivalence.Output

/-! # Brownian output laws

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
Appendix A. The lower drift enters the queue first. All paths are pinned at zero.

| Source | Lean |
| --- | --- |
| Theorem A.1 | burke_product_law |
| Theorem A.1 | burke_cut_independence |
| Theorem A.5 | multiline_invariant_distribution |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- Theorem A.1. For independent Brownian inputs with increasing drifts, the outputs R and D in
this order have the input product law (KH-E56). -/
theorem burke_product_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y : Ω → PinnedPath)
    (hB : IsDriftedBrownianMotion (fun ω => (B ω).1) P 1 a)
    (hY : IsDriftedBrownianMotion (fun ω => (Y ω).1) P 1 b)
    (hInd : IndepFun B Y P) :
    ∃ R D : Ω → PinnedPath,
      (∀ᵐ ω ∂P, IsResidual β (B ω) (Y ω) (R ω) ∧ IsDeparture β (B ω) (Y ω) (D ω)) ∧
      IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P :=
  Transfer.burke_product_law_reading P β a b hab B Y hB hY hInd

/-- Theorem A.1. At each deterministic cut, past output increments measured from the cut are
independent of the entire future workload process (KH-E57). -/
theorem burke_cut_independence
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
      ∀ y : ℝ, Indep (pastOutputIncrementSigma R D y) (futureWorkloadSigma Q y) P :=
  Transfer.burke_cut_independence_reading P β a b hab B Y hB hY hInd

/-- Theorem A.5. For positive ordered drifts and a lower independent driving drift the multiline
update preserves the Brownian product law (KH-E59 and KH-E60). -/
theorem multiline_invariant_distribution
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
        HasLaw Ybar ν P :=
  Transfer.multiline_invariant_distribution_reading P β n hn a lam hlampos ha ν hν B Y hB hY hInd

end

end KPZHorizon.Horizon.Reading
