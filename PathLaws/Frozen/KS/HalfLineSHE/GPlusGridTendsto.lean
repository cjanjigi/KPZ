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

import PathLaws.Provider.KS.HalfLineSHE.GPlusGridTendsto

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The pointwise heat-kernel limit in S, `eq:Gepslimit`, lines 1753–1764.

Proof outline. Invoke the grid Brownian bridge representation `eq:BBrep`. Continuity ensures that a path with a
negative value fails every sufficiently fine grid test. A nonnegative path passes every test. Use bounded
convergence and the accepted bridge reflection identity. -/
theorem GPlusGrid_tendsto (t x s y : ℝ) (hst : s < t) :
    ∃ hGrid : ∀ ε : Ioi (0 : ℝ),
        IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _),
      Tendsto (fun ε => GPlusGrid ε t x s y hst (hGrid ε))
        (Filter.comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝[>] 0)) (𝓝 (GPlus t x s y hst)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.GPlusGrid_tendsto_provider t x s y hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
