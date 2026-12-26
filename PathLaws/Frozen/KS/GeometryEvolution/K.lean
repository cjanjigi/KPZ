module

public import GreensCDRP.Frozen.Assumptions.CKPZ

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

namespace GeometryEvolution

/-- The weight `k(y₁,y₂)` in the proof of Dunlap–Sørensen, Proposition 2.3
(`prop:Xpreserved`, lines 946–949), with the minus height in the first coordinate. -/
noncomputable def k (p : ↥ckpz × ↥ckpz) (y : ℝ × ℝ) : ℝ :=
  Real.exp (p.1.1 y.1 + p.2.1 y.2)

end GeometryEvolution

end PathLaws.KS

end
