module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingCoordinate
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingRectangle
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingSide

@[expose] public section

open Set

namespace PathLaws.KS

/-- The coordinate increment event in `lem:chaining`, S 2578–2581. -/
def chainingIncrementEvent {Ω : Type*} (d : {d : ℕ // 0 < d})
    (I : Fin d.val → {I : Set ℝ // chainingSide I})
    (H : Ω → C(↥(chainingRectangle (fun i => (I i).val)), ℝ))
    (α : Fin d.val → Ioo (0 : ℝ) 1) (r : Fin d.val → Ioi (0 : ℝ))
    (i : Fin d.val) (p : ↥(chainingRectangle (fun j => (I j).val)))
    (u : Ioc (0 : ℝ) (r i).val)
    (hq : p.val + u.val • chainingCoordinate i ∈ chainingRectangle (fun j => (I j).val))
    (m : Ici (0 : ℝ)) : Set Ω :=
  {ω | m.val * u.val ^ (α i).val ≤ |H ω ⟨p.val + u.val • chainingCoordinate i, hq⟩ - H ω p|}

end PathLaws.KS

end
