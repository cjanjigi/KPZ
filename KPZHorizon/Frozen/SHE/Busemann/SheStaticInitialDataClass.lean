module

public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass

@[expose] public section

namespace KPZHorizon

open KPZErgodicity

/-- H `eqn:SHE_drift_cond`: the full positive Borel static class. The
approved KM static class has exactly these tails and local upper bounds;
it imposes no compact lower bound on the logarithm. -/
abbrev sheStaticInitialDataClass (lam : ℝ) : Set (ℝ → AppendixC.PositiveReal) :=
  staticInitialDataClass lam

end KPZHorizon

end
