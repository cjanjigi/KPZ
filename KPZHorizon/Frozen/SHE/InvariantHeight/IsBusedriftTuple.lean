module

public import PathLaws.Frozen.KH.Queues.PathPrefix
public import PathLaws.Frozen.KH.Queues.SimplexIntegral

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

/-- The tuple F_beta in H `thm:Busedrift`, expressed relationally by its
displayed exponential formula. The first path is Y^1. Source coordinate j
is Lean coordinate i with i.val = j-1; its prefix has j Brownian inputs.
The reused simplex guards give integrability and strictly positive finite
numerator and denominator, at every spatial argument. No off-domain
logarithm or selected queue output is defined. -/
def is_busedrift_tuple (β : PositiveTemperature) {k : ℕ}
    (Y F : Fin k → PinnedPath) : Prop :=
  ∀ i : Fin k,
    (i.1 = 0 → F i = Y i) ∧
    (0 < i.1 → ∃ hI : simplex_integrals β (pathPrefix Y i), ∀ y : ℝ,
      Real.exp (β.1 * F i y) = Real.exp (β.1 * pathPrefix Y i 0 y) *
        (simplexIntegral β ⟨pathPrefix Y i, hI⟩ y /
          simplexIntegral β ⟨pathPrefix Y i, hI⟩ 0))

end KPZHorizon

end
