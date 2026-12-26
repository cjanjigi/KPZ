module

public import KPZHorizon.Frozen.SHE.HorizonInvariant.IsNormalizedSheBoundary
public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile
public import PathLaws.Frozen.KH.WholeLineProducts.BundleProfiles
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues
open scoped NNReal

namespace KPZHorizon

/-- The pinned height evolution in H `joint_invar`, using the Cole--Hopf
formula in the proof of `thm:Busedrift`. At positive time, A is the normalized
SHE solution with initial density exp(beta F); the copied relation includes
integrability and positive finite Green masses. Positivity of A guards its
logarithm. At time zero the evolution is the identity. All coordinates use z. -/
-- ERRATUM KH-E1: subtract the height at the origin and use one common environment.
def is_kpz_height_evolution {k : ℕ} (z : GreensCDRP.NormalizedGreenFunction)
    (β : PositiveTemperature) (F : Fin k → PinnedPath) (t : ℝ≥0)
    (U : Fin k → PinnedPath) : Prop :=
  (t = 0 ∧ U = F) ∨
    ∃ ht : 0 < (t : ℝ), ∃ A : C(ℝ, Fin k → ℝ),
      is_normalized_she_boundary z β t ht
        (PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (F i).1)) A ∧
      (∀ (y : ℝ) (i : Fin k), 0 < A y i) ∧
      ∀ (y : ℝ) (i : Fin k), U i y = Real.log (A y i) / β.1

end KPZHorizon

end
