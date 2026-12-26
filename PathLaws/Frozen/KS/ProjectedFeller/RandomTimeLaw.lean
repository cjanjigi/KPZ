module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.State
public import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamples
public import PathLaws.Frozen.KS.ProjectedFeller.RegularSampleLaw
public import PathLaws.Frozen.KS.ProjectedFeller.Process
public import PathLaws.Provider.KS.ProjectedFeller.ProcessMeasurable
public import PathLaws.Frozen.KS.ProjectedFeller.UniformTime
public import Mathlib.MeasureTheory.Integral.Prod
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The law of the projected process at U_T, as in `eq:hunderlinesconverging` and Theorem 1.6(ii)
(`enu:convtomixture`). -/
noncomputable def randomTimeLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) (ν : ProbabilityMeasure (HeightTuple N)) (T : Ioi (0 : ℝ)) :
    ProbabilityMeasure (State g) :=
  have := (process_measurable_provider D g hD hg P Z hZ.1 hgc).comp
    (measurable_fst.real_toNNReal.prodMk measurable_snd)
  ProbabilityMeasure.map
    (⟨(uniformTime T : Measure ℝ).prod ((ν : Measure _).prod (regularSampleLaw P Z W hW hZ : Measure _)),
      inferInstance⟩ : ProbabilityMeasure (ℝ × (HeightTuple N × physicalSamples P Z)))
      (fun p => process D g hD hg P Z p.1.toNNReal p.2)

end ProjectedFeller
end PathLaws.KS
end
