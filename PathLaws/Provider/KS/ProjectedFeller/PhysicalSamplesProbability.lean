module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamples
import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalEvolutionExistsUniqueAe

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The regular event for `eq:KPZ` has full measure by
`physical_evolution_existsUnique_ae`. -/
theorem physicalSamples_probability_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z) :
    IsProbabilityMeasure (P.comap (Subtype.val : physicalSamples P Z → Ω)) := by
  have hsub : MeasurableSet (physicalSamples P Z) :=
    (measurableSet_toMeasurable _ _).compl
  have hnull : P {ω | ¬ HasUniquePhysicalEvolution (Z ω)} = 0 :=
    ae_iff.mp (physical_evolution_existsUnique_ae P W hW Z hZ)
  constructor
  rw [comap_subtype_coe_apply hsub, Set.image_univ, Subtype.range_coe]
  change P (toMeasurable P {ω | ¬ HasUniquePhysicalEvolution (Z ω)})ᶜ = 1
  rw [measure_compl (measurableSet_toMeasurable _ _) (measure_ne_top _ _),
    measure_toMeasurable, hnull, tsub_zero, measure_univ]

end ProjectedFeller
end PathLaws.KS
end
