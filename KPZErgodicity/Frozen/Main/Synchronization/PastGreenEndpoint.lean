module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace KPZErgodicity

abbrev PastGreenEndpoint :=
  {q : (ℝ × ℝ) × (ℝ × ℝ) // q.1.1 < q.2.1 ∧ q.2.1 ≤ 0}

end KPZErgodicity

end
