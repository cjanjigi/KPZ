module

public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

open MeasureTheory

namespace KPZHorizon

open KPZErgodicity

/-- The static line ratio in H `itm:conv`, with its real integrability
and positive finite masses recorded before division. -/
def is_she_static_ratio (G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
    (f : ℝ → AppendixC.PositiveReal) (r : ℝ)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) (v : ℝ) : Prop :=
  ∃ (hrs : r < q.1.1) (hrt : r < q.2.1),
    let num := fun z => (f z : ℝ) * G ⟨(r,z,q.2.1,q.2.2), hrt⟩
    let den := fun z => (f z : ℝ) * G ⟨(r,z,q.1.1,q.1.2), hrs⟩
    Integrable num ∧ Integrable den ∧ 0 < ∫ z, num z ∧ 0 < ∫ z, den z ∧
      v = (∫ z, num z) / (∫ z, den z)

end KPZHorizon

end
