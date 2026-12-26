module

public import PathLaws.Polymer.OCY.OcyFredholmAsymptoticsDefs

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

/-- The positive `S` for threshold `b` in BCF `ThmIntDisAsy`(a). -/
def airyLaplaceArgument (d : PositiveTime) (b : ℝ) : PositiveTime :=
  ⟨Real.exp (-(bcfAiryScale d).1 * b), Real.exp_pos _⟩

end
end KPZErgodicity.GridTail
end
