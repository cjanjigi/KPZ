module

public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3

@[expose] public section

namespace KPZErgodicity

def has_slope_growth (g : ℝ → AppendixC.PositiveReal) (lam : ℝ) : Prop :=
  (0 < lam → AppendixC.g1 g lam) ∧
  (lam < 0 → AppendixC.g2 g lam) ∧
  (lam = 0 → AppendixC.g3 g)

end KPZErgodicity

end
