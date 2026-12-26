-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Frozen.KS.HalfLineSHE.PositiveHalfLinePoint
public import PathLaws.Frozen.KS.HalfLineSHE.KilledInitialIntegrand
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation

import PathLaws.Provider.KS.HalfLineSHE.GPlusGridInitialTendsto

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS

/-- The positive initial convolutions converge in S, `eq:dettermconverges`, lines 1824–1832 (KS-E41).

Proof outline. At starting time zero, apply the kernel limit with the free heat kernel times the exponential datum
as an integrable majorant on the half-line. -/
theorem GPlusGrid_initial_tendsto (θ t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    ∃ hGrid : ∀ (n : ℕ) (y : ℝ),
        IntegrableOn (gridHeatWeight (dyadicMesh n) 0 ⟨t, ht⟩ y x) (positiveOrthant _),
      let f := fun n => gridInitialIntegrand (dyadicMesh n) θ t x ht (hGrid n)
      let g := killedInitialIntegrand σ₊ θ (positiveHalfLinePoint t x ht hx)
      (∀ n, IntegrableOn (f n) (Ioi 0)) ∧ IntegrableOn g (Ioi 0) ∧
      Tendsto (fun n => ∫ y in Ioi 0, f n y) atTop (𝓝 (∫ y in Ioi 0, g y)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.GPlusGrid_initial_tendsto_provider θ t x ht hx
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
