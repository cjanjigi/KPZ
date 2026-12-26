module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import PathLaws.Frozen.KS.BridgeReflection.GPlus
public import PathLaws.Frozen.KS.HalfLineGrid.GridInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.GridWalshIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPrecutGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveSurvival
public import PathLaws.Frozen.KS.HalfLineGrid.NegativeSurvival
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineSign
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineNoiseSet

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The restricted-noise sigma-algebra of S, `cor:phipmmeasurable`, lines 1718–1722, augmented by ambient measurable
null events. Use every ambient measurable representative of each Borel-set increment, so changing any given
increment by an almost-sure equality leaves this sigma-algebra unchanged. -/
@[instance_reducible] noncomputable def halfLineNoiseSigma {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (σ : HalfLineSign) : MeasurableSpace Ω :=
  (⨆ A : HalfLineNoiseSet σ, ⨆ f : Ω → ℝ,
    ⨆ (_ : Measurable f ∧ f =ᵐ[P] W (indicatorConstLp 2 A.2.2.1 A.2.2.2 (1 : ℝ))),
      MeasurableSpace.comap f inferInstance) ⊔ nullSigmaAlgebra P

end PathLaws.KS

end
