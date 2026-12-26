module

public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory ProbabilityTheory

/-- The physical Green restriction in `UUdef` is measurable at temperature one. -/
theorem measurable_physicalGreen :
    Measurable (fun z : GreensCDRP.NormalizedGreenFunction => GreensCDRP.sheGreen z 1) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  have hq : q.1.1 < q.1.2.2.1 := q.2
  exact (continuous_eval_const
    ((⟨q.1, hq.le⟩ : GreensCDRP.timeOrderedQuadruples), (1 : ℝ))).measurable.const_mul _

/-- The extension marginal in `UUdef` and `b379` has the same full strict-time
temperature-one Green law in any white-noise realization by
`normalizedGreenField_identDistrib_of_whiteNoise`. -/
theorem physicalGreen_map_eq_of_extension_marginal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (M : SHEModel Ω)
    {ν : Measure Gamma} {G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)}
    (hG : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hlaw : Measure.map Prod.fst ν = Measure.map G M.probability)
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {W : GreensCDRP.SpaceTimeNoise Ω'}
    {Z : GreensCDRP.NormalizedGreenField Ω'} (hW : GreensCDRP.IsWhiteNoise μ W)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z) :
    Measure.map Prod.fst ν = Measure.map (fun ω => GreensCDRP.sheGreen (Z ω) 1) μ := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  have hphys : G = fun ω => GreensCDRP.sheGreen (M.green ω) 1 :=
    funext fun ω => ContinuousMap.ext (hG ω)
  rw [hlaw, hphys]
  exact ((normalizedGreenField_identDistrib_of_whiteNoise
    M.probability μ M.noise W M.whiteNoise hW M.green Z M.rnField hZ).comp
      measurable_physicalGreen).map_eq

end KPZErgodicity
