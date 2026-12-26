module

public import ExtremeDecomposition.Frozen.Core.ConvexSpace.IsSimplex
public import ExtremeDecomposition.Frozen.Core.ConvexSpace.IsConvexMeasurableIsomorphism

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

/-- Admissible extremality: Dynkin §2.1, lines 65–75, defines the predicate; §2.2.A, line 85, supplies measurable evaluations. -/
def GuardedExtremePoint {Z : Type*} (M : Set (Z → ℝ≥0∞)) [MeasurableSpace M]
    (φ : Z → ℝ≥0∞) : Prop :=
  HasMeasurableEvaluations M ∧ IsExtremePoint M φ

/-- Admissible barycentre: Dynkin §2.1, lines 65–75, with the barycentre formula at lines 87–94. -/
def GuardedBarycentre {Z : Type*} (M : Set (Z → ℝ≥0∞)) [MeasurableSpace M]
    (μ : ProbabilityMeasure M) (φ : Z → ℝ≥0∞) : Prop :=
  HasMeasurableEvaluations M ∧ IsBarycentre M μ φ

/-- Admissible structure preservation: Dynkin §2.1, lines 65–75; evaluation admissibility is supplied at §2.2.A, line 85. -/
def GuardedPreservesConvexStructure {Z W : Type*} (M : Set (Z → ℝ≥0∞))
    (N : Set (W → ℝ≥0∞)) [MeasurableSpace M] [MeasurableSpace N] (T : M → N) : Prop :=
  HasMeasurableEvaluations M ∧ HasMeasurableEvaluations N ∧ PreservesConvexStructure M N T

/-- Admissible convex isomorphism: Dynkin §2.1, lines 65–75; evaluation admissibility is supplied at §2.2.A, line 85. -/
def GuardedConvexMeasurableIsomorphism {Z W : Type*} (M : Set (Z → ℝ≥0∞))
    (N : Set (W → ℝ≥0∞)) [MeasurableSpace M] [MeasurableSpace N] (T : M ≃ N) : Prop :=
  HasMeasurableEvaluations M ∧ HasMeasurableEvaluations N ∧ IsConvexMeasurableIsomorphism M N T

/-- Under admissibility, guarded extremality agrees with `IsExtremePoint` (§2.2.A). -/
theorem guardedExtremePoint_iff {Z : Type*} (M : Set (Z → ℝ≥0∞)) [MeasurableSpace M]
    (h : HasMeasurableEvaluations M) (φ : Z → ℝ≥0∞) :
    GuardedExtremePoint M φ ↔ IsExtremePoint M φ := ⟨And.right, fun p => ⟨h, p⟩⟩

/-- Under admissibility, guarded barycentres agree with `IsBarycentre` (§2.1). -/
theorem guardedBarycentre_iff {Z : Type*} (M : Set (Z → ℝ≥0∞)) [MeasurableSpace M]
    (h : HasMeasurableEvaluations M) (μ : ProbabilityMeasure M) (φ : Z → ℝ≥0∞) :
    GuardedBarycentre M μ φ ↔ IsBarycentre M μ φ := ⟨And.right, fun p => ⟨h, p⟩⟩

/-- Under admissibility, guarded preservation agrees with `PreservesConvexStructure` (§2.2). -/
theorem guardedPreservesConvexStructure_iff {Z W : Type*} (M : Set (Z → ℝ≥0∞))
    (N : Set (W → ℝ≥0∞)) [MeasurableSpace M] [MeasurableSpace N]
    (hM : HasMeasurableEvaluations M) (hN : HasMeasurableEvaluations N) (T : M → N) :
    GuardedPreservesConvexStructure M N T ↔ PreservesConvexStructure M N T :=
  ⟨fun h => h.2.2, fun h => ⟨hM, hN, h⟩⟩

/-- Under admissibility, guarded isomorphisms agree with `IsConvexMeasurableIsomorphism` (§2.2). -/
theorem guardedConvexMeasurableIsomorphism_iff {Z W : Type*} (M : Set (Z → ℝ≥0∞))
    (N : Set (W → ℝ≥0∞)) [MeasurableSpace M] [MeasurableSpace N]
    (hM : HasMeasurableEvaluations M) (hN : HasMeasurableEvaluations N) (T : M ≃ N) :
    GuardedConvexMeasurableIsomorphism M N T ↔ IsConvexMeasurableIsomorphism M N T :=
  ⟨fun h => h.2.2, fun h => ⟨hM, hN, h⟩⟩

/-- A simplex has measurable evaluations, by `IsSimplex` and `IsConvexMeasurableSpace` (§2.2). -/
theorem IsSimplex.hasMeasurableEvaluations {Z : Type*} (M : Set (Z → ℝ≥0∞))
    [MeasurableSpace M] (h : IsSimplex M) : HasMeasurableEvaluations M := h.1.1

/-! The continuous-flow comparison (Q2, lines 1343–1353) assumes a continuous realization.
For DY-E30/E32 (lines 438–444 and 1353), positive-time invariance implies zero-time
invariance by composition with the semigroup: μP₀ = (μPₜ)P₀ = μPₜ = μ for t > 0. -/

end ExtremeDecomposition.PositiveFunctions

end
