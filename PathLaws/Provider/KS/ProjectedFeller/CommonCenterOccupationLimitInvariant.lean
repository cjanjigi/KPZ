module

public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterRandomTimeLaw
public import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterKernel
public import PathLaws.Frozen.KS.ProjectedFeller.IsInvariantMeasure
import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterContinuous
import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterEquivariant
import PathLaws.Frozen.KS.ProjectedFeller.CommonCenterFeller
import PathLaws.Frozen.KS.ProjectedFeller.OccupationLimitInvariant
import PathLaws.Frozen.KS.ProjectedFeller.RandomTimeLawEqOccupationLaw

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

set_option linter.unusedVariables false in
/-- Occupation limits are invariant in `prop:noVshaped`, after
`eq:hunderlinesconverging`, with KS-E28. -/
theorem commonCenter_occupation_limit_invariant_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : NormalizedGreenField Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z)
    (ν : ProbabilityMeasure (HeightTuple 2)) (T : ℕ → Ioi (0 : ℝ))
    (hTmono : Monotone T) (hT : Tendsto (fun n => (T n).1) atTop atTop)
    (μ : ProbabilityMeasure (State commonCenter))
    (hlim : Tendsto (fun n => commonCenterRandomTimeLaw P Z W hW hZ ν (T n)) atTop (𝓝 μ)) :
    IsInvariantMeasure (commonCenterKernel P Z W hW hZ) μ := by
  -- The common-centered kernel is a Feller semigroup.
  obtain ⟨hK, hzero, hcomp, hFeller⟩ := commonCenter_feller P Z W hW hZ
  let : IsMarkovKernel (commonCenterKernel P Z W hW hZ) := hK
  let : PolishSpace (State commonCenter) :=
    (isClosed_eq commonCenter_continuous continuous_const).polishSpace
  -- Independent uniform observation gives the occupation law.
  have hOcc := hlim
  have hEq : (fun n => commonCenterRandomTimeLaw P Z W hW hZ ν (T n)) =
      (fun n => occupationLaw (commonCenterKernel P Z W hW hZ)
        (oneTimeLaw diagonalConstants commonCenter (fun _ => rfl)
          commonCenter_equivariant P Z W hW hZ commonCenter_continuous ν 0) (T n)) := by
    funext n
    exact randomTimeLaw_eq_occupationLaw diagonalConstants commonCenter (fun _ => rfl)
      commonCenter_equivariant P Z W hW hZ commonCenter_continuous ν (T n)
  rw [hEq] at hOcc
  -- Apply the occupation-limit invariance theorem.
  exact occupation_limit_invariant (commonCenterKernel P Z W hW hZ) hzero hcomp hFeller
    (oneTimeLaw diagonalConstants commonCenter (fun _ => rfl)
      commonCenter_equivariant P Z W hW hZ commonCenter_continuous ν 0)
    T hT μ hOcc

end PathLaws.KS.ProjectedFeller
