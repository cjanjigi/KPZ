module

public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedSigma
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.ExtendedExceptionalSlopes
public import KPZErgodicity.Frozen.Main.PointLimit.IsPointBusemannLimit
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedProbability

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The completed full event `Ω̂₀` of `pr:buslim` on which the point limit
`eq:buslimhat` holds at every nonexceptional slope. -/
def is_extended_point_busemann_limit_event {D : Set ℝ}
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (E : Set (ExtendedSpace HermiteSobolev.HDual D)) : Prop :=
  @MeasurableSet _ (extendedSigma ν) E ∧ extendedProbability ν E = 1 ∧
  ∀ p ∈ E, ∀ a : ℝ, a ∉ extendedExceptionalSlopes (F p) →
    ∃ ha : a ∈ equalSignDomain (F p),
      is_point_busemann_limit (Z p.1) (F p) ⟨a, ha⟩

end KPZErgodicity

end
