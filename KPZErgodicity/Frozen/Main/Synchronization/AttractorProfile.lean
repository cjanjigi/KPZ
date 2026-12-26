module

public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.NormalizedBusemannSpatialProfile
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def attractorProfile (b : SignedCocycle) (lam : ℝ)
    (sig : BusemannSign) : C(ℝ, ℝ) :=
  ⟨fun x => Real.exp (normalizedBusemannSpatialProfile b lam sig x),
    Real.continuous_exp.comp (normalizedBusemannSpatialProfile b lam sig).continuous⟩

end KPZErgodicity

end
