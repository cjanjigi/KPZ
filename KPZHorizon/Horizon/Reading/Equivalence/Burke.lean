module

public import KPZHorizon.Horizon.Reading.Definitions.Burke
public import PathLaws.Frozen.KH.StationaryOCYBurke.BurkeFull
public import PathLaws.Frozen.KH.StationaryOCYBurke.BurkeFullFreeEnergy
public import PathLaws.Frozen.KH.StationaryOCYBurke.BlppBurke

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

/-- Zhang, `cor:Burke`. Transport the frozen result to the horizon notation. -/
theorem burke_full_reading (n : ℕ+) (β : QueueRate)
    (P : Measure (Model β n.val)) [hP : IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (pathOutput x) P ∧
      (∀ k, IsStandardBrownianOn (horizontalInterval x k) (fun s M => horizontal M x k s) P) ∧
      (∀ i, HasLaw (fun M => verticalRatio M (x.val i) i) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P) ∧
      (∀ᵐ M ∂P, ∀ k, Continuous (horizontal M x k)) :=
  @PathLaws.StationaryOCY.burke_full n β P hP hB hind x

/-- Zhang, `cor:Burke`. Transport the frozen result to the horizon notation. -/
theorem burke_full_free_energy_reading (n : ℕ+) (β : QueueRate)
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
  @PathLaws.StationaryOCY.burke_full_free_energy n β P hP hB hind x

/-- Zhang, `cor:BLPP-Burke`. Transport the frozen result to the horizon notation. -/
theorem blpp_burke_reading (n : ℕ+)
    (P : Measure (LastPassageModel n.val)) [hP : IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : LastPassageModel n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (lppOutput x) P ∧
      (∀ k, IsStandardBrownianOn (horizontalInterval x k)
        (fun s M => horizontalAlong (fun k u => lastPassage M u k) x k s) P) ∧
      (∀ i, HasLaw (fun M => -lppVertical M (x.val i) i) (expMeasure 1) P) ∧
      (∀ᵐ M ∂P, ∀ k, Continuous (horizontalAlong (fun k u => lastPassage M u k) x k)) :=
        @PathLaws.StationaryOCY.blpp_burke n P hP hB hind x

end

end KPZHorizon.Horizon.Reading.Transfer
