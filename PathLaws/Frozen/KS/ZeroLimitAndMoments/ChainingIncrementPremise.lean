module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingIncrementEvent

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PathLaws.KS

/-- The coordinate increment tail premise in `lem:chaining`, S lines 2577–2585. -/
def chainingIncrementPremise {Ω : Type*} [MeasurableSpace Ω]
    (d : {d : ℕ // 0 < d}) (I : Fin d.val → {I : Set ℝ // chainingSide I})
    (P : ProbabilityMeasure Ω)
    (H : {H : Ω → C(↥(chainingRectangle (fun i => (I i).val)), ℝ) // Measurable H})
    (α : Fin d.val → Ioo (0 : ℝ) 1) (β r : Fin d.val → Ioi (0 : ℝ))
    (C : ℝ) (c : Ioi (0 : ℝ)) : Prop :=
  let T := chainingRectangle (fun i => (I i).val)
  0 < C ∧
    ∀ (i : Fin d.val) (p : T) (u : Ioc (0 : ℝ) (r i).val),
      ∀ hq : p.val + u.val • chainingCoordinate i ∈ T,
        ∀ m : Ici (0 : ℝ),
          (P : Measure Ω) (chainingIncrementEvent d I H.val α r i p u hq m) ≤
            ENNReal.ofReal (C * Real.exp (-c.val * m.val ^ (β i).val))

end PathLaws.KS

end
