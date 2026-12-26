module

public import PathLaws.LastPassage.BrownianContinuumFiniteDistributions

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PathLaws.DL

local notation "I" => StrictTimeRectangleIndex
local notation "K" => strictTimeRectangle
local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

local instance (i : I) : CompactSpace (K i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

local instance (i : StrictTimeRectangleIndex) :
    CompactSpace (brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- Every weak limit of the actual joint interpolants glues to a global law
with the same finite continuum limits, by
`brownianJointLaw_limit_compatible_measure`, `exists_globalLaw_of_compatible`,
and `brownian_continuum_finite_distributions_of_interpolant_limit` (DOV §11). -/
theorem brownian_joint_limit_finite_distributions {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Q : ProbabilityMeasure (∀ i : I, C(K i, ℝ)))
    (hQ : Tendsto (fun n => brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀
      μ W hW (φ n)) atTop (𝓝 Q)) :
    ∃ P : ProbabilityMeasure C(X, ℝ),
      P.map physicalRestrictions = Q ∧
      ∀ (m : ℕ) (z : Fin m → X),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
          atTop (fun g : C(X, ℝ) => fun j => g (z j))
          (fun _ => μ.completion) P.toMeasure := by
  -- Compatibility of the actual joint limit gives a glued global law.
  have hc := brownianJointLaw_limit_compatible_measure R₀ a₀ b₀ c₀ d₀
    hR₀ hab₀ hbc₀ hcd₀ μ W hW hind Q φ hφ hQ
  obtain ⟨P, hP⟩ := exists_globalLaw_of_compatible Q hc
  have hPeq : P.map physicalRestrictions = Q := ProbabilityMeasure.toMeasure_injective hP
  refine ⟨P, hPeq, ?_⟩
  -- Continuous finite evaluations carry the joint weak convergence to P.
  apply brownian_continuum_finite_distributions_of_interpolant_limit μ W hW hind P φ hφ
  intro m z
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ
    (continuous_finiteRestrictionEvaluation z)
  have heq : Q.map (finiteRestrictionEvaluation z) =
      P.map (fun g => fun j => g (z j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Q.toMeasure.map (finiteRestrictionEvaluation z) =
      P.toMeasure.map (fun g => fun j => g (z j))
    rw [← hP]
    change (P.toMeasure.map physicalRestrictions).map (finiteRestrictionEvaluation z) = _
    rw [Measure.map_map (continuous_finiteRestrictionEvaluation z).measurable
      measurable_physicalRestrictions]
    congr 1
  change Tendsto (fun n => (brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀
    μ W hW (φ n)).map (finiteRestrictionEvaluation z)) atTop
    (𝓝 (Q.map (finiteRestrictionEvaluation z))) at ht
  rw [heq] at ht
  exact ht

end PathLaws.DL
