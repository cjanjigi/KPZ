module

public import PathLaws.LastPassage.BrownianLimitSlabIndependence

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- The ordinary finite-distribution certificate rearranges into dependent slab
blocks by `continuous_slabEvaluationRearrange` (DOV §11). -/
theorem brownian_slab_finite_distributions_of_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) P.toMeasure) :
    ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun i j => g (z i j))
        (fun _ => μ.completion) P.toMeasure := by
  intro ι _ N z
  -- The continuous coordinate rearrangement preserves the supplied limit law.
  have h := (hlim _ (slabEvaluationPoints N z)).continuous_comp
    (continuous_slabEvaluationRearrange N)
  apply h.congr
  · intro n
    filter_upwards with ω
    rfl
  · filter_upwards with g
    exact slabEvaluationPoints_rearrange N z g

/-- Any supplied Brownian continuum limit with the ordinary finite-distribution
certificate has independent continuous slab fields, including touching slabs,
by `slab_finite_law_including_empty_blocks` and
`slab_continuous_fields_independent` (DOV §11). -/
theorem brownian_limit_slab_fields_independent_of_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : ProbabilityTheory.iIndepFun W μ)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) P.toMeasure) :
    ∀ (ι : Type) (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
      [∀ i, SecondCountableTopology (Y i)] [∀ i, LocallyCompactSpace (Y i)]
      (c : ∀ i, C(Y i, X)) (a b : ι → ℝ),
      (∀ i y, a i ≤ (c i y).1 2) → (∀ i y, (c i y).1 3 ≤ b i) →
      (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
      ProbabilityTheory.iIndepFun (fun i (g : C(X, ℝ)) => g.comp (c i)) P.toMeasure := by
  -- Reindex the supplied finite vectors, then pass the eventual product law to P.
  have hblock := brownian_slab_finite_distributions_of_limit μ W P φ hlim
  have hstrict := brownian_limit_strict_slab_finite_law_of_block_limit μ W hW hind P φ hφ hblock
  -- Shrinking slabs and restoring empty blocks gives all weakly separated finite laws.
  have hfinite : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X)
      (a b : ι → ℝ),
      (∀ i j, a i ≤ (z i j).1 2) → (∀ i j, (z i j).1 3 ≤ b i) →
      (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
      P.toMeasure.map (fun g i j => g (z i j)) =
        Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j))) := by
    intro ι _ N z a b hat hsb hsep
    exact slab_finite_law_including_empty_blocks P hstrict N z a b hat hsb hsep
  intro ι Y _ _ _ c a b hat hsb hsep
  -- Evaluation cylinders determine the laws of the continuous fields.
  exact slab_continuous_fields_independent P Y c
    (slab_evaluation_process_independent P hfinite Y (fun i => c i) a b hat hsb hsep)

end PathLaws.DL
