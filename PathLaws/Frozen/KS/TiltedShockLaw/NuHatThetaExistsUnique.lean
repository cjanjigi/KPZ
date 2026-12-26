-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.TiltDensity
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import PathLaws.Provider.KS.TiltedShockLaw.NuHatThetaExistsUnique

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- The origin Gamma mean normalizes the unique probability tilt (S, `eq:RNderiv`,
lines 535–539, and `eq:Rdef`, lines 1365–1370). Weight the full-measure
positive derivative locus and push it forward to pinned pairs. The Gamma first
moment gives mass one, and Radon–Nikodym uniqueness determines the measure. -/
theorem nuHatTheta_existsUnique (θ : Ioi (0 : ℝ)) :
    ∃! μ, IsProbabilityMeasure μ ∧ μ ≪ nuTheta θ ∧
      ∀ᵐ p ∂nuTheta θ, ∃ hp : p ∈ positiveGapDerivative,
        μ.rnDeriv (nuTheta θ) p = tiltDensity θ ⟨p, hp⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.nuHatTheta_existsUnique_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
