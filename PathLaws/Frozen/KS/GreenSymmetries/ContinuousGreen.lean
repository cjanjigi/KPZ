module

public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace PathLaws.KS

open GreensCDRP

/-- The process space `C(ℝ⁴_↑; ℝ)` in Dunlap–Sørensen,
`prop:invariances` (lines 984–987), with endpoints stored in start-to-end order. -/
abbrev ContinuousGreen := C(↥strictTimeOrderedQuadruples, ℝ)

end PathLaws.KS

end
