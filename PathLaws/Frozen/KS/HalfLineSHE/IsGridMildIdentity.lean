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
public import PathLaws.Frozen.KS.HalfLineSHE.WalshTerm
public import PathLaws.Frozen.KS.HalfLineSHE.WalshTermIntegral

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The grid mild identity at a positive endpoint in S, `eq:phiepsmild`,
lines 1774–1777 (KS-E41). The pre-cut and closed-grid values agree there. -/
def IsGridMildIdentity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    (ε : Ioi (0 : ℝ)) (θ : ℝ) (Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ) (t x : Ioi (0 : ℝ))
    (hGrid : ∀ s y (hst : s < (t : ℝ)),
      IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _))
    (J : {J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P //
      IsWalshIntegral P W 0 (noiseFiltration P W 0) J})
    (X : WalshTerm P W (gridWalshIntegrand ε Φ t x hGrid)) : Prop :=
  let f := gridInitialIntegrand ε θ t x t.2 (fun y => hGrid 0 y t.2)
  IntegrableOn f (Ioi 0) ∧ Φ t x =ᵐ[P] fun ω => (∫ y in Ioi 0, f y) + walshTerm J X ω

end PathLaws.KS

end
