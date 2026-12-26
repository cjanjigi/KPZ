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
public import PathLaws.Provider.KS.ProjectedFeller.PhysicalSamplesProbability
public import PathLaws.Frozen.KS.ProjectedFeller.ForwardTransitionLaw
public import PathLaws.Frozen.KS.ProjectedFeller.Process
public import PathLaws.Provider.KS.ProjectedFeller.ProcessMeasurable
public import Mathlib.MeasureTheory.Integral.Prod
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

/-- The projected transition law `P_t^π(f,·)`, Proposition 2.1 (`prop:projected-feller`).
The full-probability regular sample space carries the restriction of the original Green
law. The kernel takes elapsed time and a state in the projection image (KS-E7, KS-E9). -/
noncomputable def kernel
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) :
    Kernel (ℝ≥0 × State g) (State g) where
  toFun p := forwardTransitionLaw D g hD hg P Z W hW hZ hgc p.1 p.2
  measurable' := by
    have hm : Measurable (fun p : (ℝ≥0 × State g) × physicalSamples P Z =>
        process D g hD hg P Z p.1.1 (p.1.2.1, p.2)) :=
      (process_measurable_provider D g hD hg P Z hZ.1 hgc).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    let := physicalSamples_probability_provider P Z W hW hZ
    have hl := (Measure.measurable_map _ hm).comp (Measurable.map_prodMk_left
      (ν := P.comap (Subtype.val : physicalSamples P Z → Ω)))
    change Measurable (fun p : ℝ≥0 × State g =>
      (P.comap (Subtype.val : physicalSamples P Z → Ω)).map
        (fun ω => process D g hD hg P Z p.1 (p.2.1, ω)))
    simpa only [Function.comp_def, Measure.map_map hm measurable_prodMk_left] using hl

end ProjectedFeller
end PathLaws.KS
end
