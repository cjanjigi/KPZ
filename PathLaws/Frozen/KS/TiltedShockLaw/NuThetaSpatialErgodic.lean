-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.SpatialCenterOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import Mathlib.Dynamics.Ergodic.Ergodic
import PathLaws.Provider.KS.TiltedShockLaw.NuThetaSpatialErgodic

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Spatial reanchoring preserves ν_θ and the real-shift action is ergodic
(S, lines 1216–1220, citing `eq:nuthetadef` and `lem:Dshift`). Take the product of the
Brownian reanchoring laws and transfer ergodicity through the shift-covariant queue. -/
theorem nuTheta_spatial_ergodic (θ : Ioi (0 : ℝ)) :
    (∀ x : ℝ, MeasurePreserving (spatialCenterOnX0 θ x) (nuThetaOnX0 θ) (nuThetaOnX0 θ)) ∧
    ∀ A : Set (X0 θ), MeasurableSet A →
      (∀ x : ℝ, spatialCenterOnX0 θ x ⁻¹' A =ᵐ[nuThetaOnX0 θ] A) →
      EventuallyEmptyOrUniv A (ae (nuThetaOnX0 θ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.nuTheta_spatial_ergodic_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
