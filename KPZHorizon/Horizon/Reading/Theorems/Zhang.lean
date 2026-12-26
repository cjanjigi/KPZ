module

public import KPZHorizon.Horizon.Reading.Definitions.Burke
public import KPZHorizon.Horizon.Reading.Equivalence.Burke

/-! # The Burke property at all levels

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
Ruixuan Zhang, *A Stein Proof of the Burke Property for the Stationary O’Connell–Yor Polymer*
(arXiv:2609.18214v1). The horizontal processes start at the corners of the path.
The campaign records corrections in campaigns/kpz-horizon/ERRATA.md.

| Source | Lean |
| --- | --- |
| Zhang, `cor:Burke` | independent_gamma_ratios |
| Zhang, `cor:Burke` | independent_log_gamma_increments |
| Zhang, `cor:BLPP-Burke` | independent_last_passage_increments |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- Zhang, `cor:Burke`. Along each down-right path the horizontal Brownian processes and
vertical gamma ratios are mutually independent. The gamma parameters are shape β⁻¹ and rate
β⁻². -/
theorem independent_gamma_ratios (n : ℕ+) (β : QueueRate)
    (P : Measure (Model β n.val)) [hP : IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (pathOutput x) P ∧
      (∀ k, IsStandardBrownianOn (horizontalInterval x k) (fun s M => horizontal M x k s) P) ∧
      (∀ i, HasLaw (fun M => verticalRatio M (x.val i) i) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P) ∧
      (∀ᵐ M ∂P, ∀ k, Continuous (horizontal M x k)) :=
  @Transfer.burke_full_reading n β P hP hB hind x

/-- Zhang, `cor:Burke`. In free-energy coordinates the horizontal processes and vertical scaled
log-gamma variables are mutually independent. Each vertical increment is the scaled log of its
ratio. -/
theorem independent_log_gamma_increments (n : ℕ+) (β : QueueRate)
    (P : Measure (Model β n.val)) [hP : IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (freeEnergyOutput x) P ∧
      (∀ k, IsStandardBrownianOn (horizontalInterval x k) (fun s M => horizontal M x k s) P) ∧
      (∀ i, HasLaw (fun M => verticalEnergy M (x.val i) i) (scaledLogGammaLaw β) P) ∧
      (∀ᵐ M ∂P, (∀ k, Continuous (horizontal M x k)) ∧
        ∀ i, 0 < verticalRatio M (x.val i) i ∧ verticalEnergy M (x.val i) i = β.val⁻¹ * Real.log
          (verticalRatio M (x.val i) i)) :=
  @Transfer.burke_full_free_energy_reading n β P hP hB hind x

/-- Zhang, `cor:BLPP-Burke`. In stationary Brownian last passage the horizontal Brownian
processes and vertical increments on a down-right path are mutually independent. Each negated
vertical increment is exponential with rate one. -/
theorem independent_last_passage_increments (n : ℕ+)
    (P : Measure (LastPassageModel n.val)) [hP : IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : LastPassageModel n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (lppOutput x) P ∧
      (∀ k, IsStandardBrownianOn (horizontalInterval x k)
        (fun s M => horizontalAlong (fun k u => lastPassage M u k) x k s) P) ∧
      (∀ i, HasLaw (fun M => -lppVertical M (x.val i) i) (expMeasure 1) P) ∧
      (∀ᵐ M ∂P, ∀ k, Continuous (horizontalAlong (fun k u => lastPassage M u k) x k)) :=
  @Transfer.blpp_burke_reading n P hP hB hind x

end

end KPZHorizon.Horizon.Reading
