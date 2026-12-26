module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory

namespace KPZHorizon

/-- The ambient function sigma algebra for H `thm:SHE_Buse_unique`.
It is the final sigma algebra of the inclusion of continuous tuples with
their compact-open Borel sigma algebra. Thus laws supported on continuous
tuples retain exactly the source law on `C(ℝ, ℝ^k)`. -/
@[instance_reducible]
def sheTupleFunctionSigma (k : ℕ) : MeasurableSpace (ℝ → Fin k → ℝ) :=
  MeasurableSpace.map (fun f : C(ℝ, Fin k → ℝ) => fun x i => f x i)
    (borel C(ℝ, Fin k → ℝ))

end KPZHorizon

end
