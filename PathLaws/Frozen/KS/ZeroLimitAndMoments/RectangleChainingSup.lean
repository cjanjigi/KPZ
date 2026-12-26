module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingPairDomain
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingSide
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingRadius

@[expose] public section

open Set
open scoped BigOperators ENNReal Topology

namespace PathLaws.KS

/-- The supremum in `lem:chaining`, S lines 2586–2594. Its values are
extended nonnegative reals so that unbounded increments can be included in the tail event. -/
noncomputable def rectangleChainingSup (d : {d : ℕ // 0 < d})
    (I : Fin d.val → {I : Set ℝ // chainingSide I})
    (H : C(↥(chainingRectangle (fun i => (I i).val)), ℝ))
    (α : Fin d.val → Ioo (0 : ℝ) 1) (β r : Fin d.val → Ioi (0 : ℝ)) : ℝ≥0∞ :=
  let T := chainingRectangle (fun i => (I i).val)
  ⨆ (p : T) (q : T) (_ : chainingPairDomain (fun i => (r i).val) p q),
    ENNReal.ofReal (|H q - H p| /
      ∑ i, |q.val i - p.val i| ^ (α i).val *
        (Real.log (2 * (chainingRadius d α r) ^ (1 / (α i).val) /
          |q.val i - p.val i|)) ^ (1 / (β i).val))

end PathLaws.KS

end
