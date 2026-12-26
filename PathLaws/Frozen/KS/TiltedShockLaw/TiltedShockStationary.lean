-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatTheta
public import PathLaws.Frozen.KS.TiltedShockLaw.ShockTriple
public import PathLaws.Frozen.KS.TiltedShockLaw.IsShockCrossing
public import PathLaws.Frozen.KS.QueueLaw.IsPhysicalSolutionAtZero
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Probability.HasLaw
import PathLaws.Provider.KS.TiltedShockLaw.TiltedShockStationary

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Shock-frame stationarity (S, Theorem 1.8, `thm:nuhat`, KS-E4–E6 and
KS-E16–E18). Slope and order preservation give one crossing process. Apply
`lem:nuhatexpectation` and `lem:idempotence`, then control the displaced
averaging window. The proof cites `prop:mu-invariant` at the step that uses
the pinned pair law supplied by `prop:joint-stationarity`.
At the crossing, the log-sum commutes with centering. -/
theorem tilted_shock_stationary (θ : Ioi (0 : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (F : Ω → HeightState × HeightState) (hF : HasLaw F (nuHatTheta θ) P)
    (hIndep : Indep (MeasurableSpace.comap F inferInstance)
      (noiseSigma P W (0 : EReal) ⊤ (EReal.coe_lt_top 0)) P)
    (hMinus hPlus hV : Ω → Ici (0 : ℝ) → HeightProfile)
    (hh : ∀ᵐ ω ∂P,
      is_physical_solution_at_zero (Z ω) (F ω).1.1 (hMinus ω) ∧
      is_physical_solution_at_zero (Z ω) (F ω).2.1 (hPlus ω) ∧
      is_physical_solution_at_zero (Z ω) (mixingV (F ω).1.1 (F ω).2.1) (hV ω)) :
    ∃ b : Ici (0 : ℝ) → Ω → ℝ,
      (∀ t, AEMeasurable (b t) P) ∧
      (∀ᵐ ω ∂P, ∀ t, isShockCrossing (hMinus ω t) (hPlus ω t) (b t ω)) ∧
      ∀ t,
        let centerMinus := fun ω => spatialCenterPinned (b t ω) (hMinus ω t)
        let centerPlus := fun ω => spatialCenterPinned (b t ω) (hPlus ω t)
        HasLaw (fun ω => (centerMinus ω, centerPlus ω)) (nuHatTheta θ) P ∧
        HasLaw (fun ω => (centerMinus ω, centerPlus ω, spatialCenterPinned (b t ω) (hV ω t)))
          ((nuHatTheta θ).map shockTriple) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.tilted_shock_stationary_provider θ P W hW Z hZ F hF hIndep hMinus hPlus hV hh
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
