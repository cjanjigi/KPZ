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
public import PathLaws.Frozen.KS.HalfLineSHE.TiltedPolymerFamily
public import PathLaws.Frozen.KS.HalfLineSHE.PartitionWeightedEventWeight
public import PathLaws.Frozen.KS.HalfLineSHE.PartitionWeightedAnnealedMass
public import PathLaws.Frozen.KS.HalfLineSHE.EqOfIsTiltedPolymer

import PathLaws.Provider.KS.HalfLineSHE.PartitionWeightedAnnealedMassEq

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The KS-E42 annealed event mass for S, `eq:limphi`, lines 1816–1823, is independent of the
conull carrier and the certified realization of `eq:Qdef`. -/
theorem partitionWeightedAnnealedMass_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {hW : IsWhiteNoise P W}
    {Z : Ω → NormalizedGreenFunction} {hZ : IsNormalizedGreenField P W Z}
    {θ : ℝ} {t : Ioi (0 : ℝ)} {x : ℝ} (Q R : TiltedPolymerFamily P W hW Z hZ θ t x)
    (A : {A : Set (GreensCDRP.Path 0 t) // MeasurableSet A})
    (hQ : Integrable (partitionWeightedEventWeight Q A) (P.comap (Subtype.val : Q.E → Ω)))
    (hR : Integrable (partitionWeightedEventWeight R A) (P.comap (Subtype.val : R.E → Ω))) :
    partitionWeightedAnnealedMass Q A hQ = partitionWeightedAnnealedMass R A hR :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.partitionWeightedAnnealedMass_eq_provider Q R A hQ hR
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
