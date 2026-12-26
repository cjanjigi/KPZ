-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Probability.IdentDistrib
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import Mathlib.Probability.Independence.Basic
public import PathLaws.Frozen.KS.GreenSymmetries.Is_physical_height_with_drift
public import PathLaws.Frozen.KS.GreenSymmetries.HeightInShearedFrame
public import PathLaws.Frozen.KS.GreenSymmetries.HeightWithShearCorrection
import PathLaws.Provider.KS.GreenSymmetries.HeightShearIdentDistrib

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The whole height-path law in Dunlap–Sørensen, `rmk:shear`, `eq:h_shear`
(lines 1005–1018), with the KS-E11 correction for independent random initial data.
A deterministic profile is included by taking `F` constant. The two solutions
use the same Green field on one event for all their space-time coordinates.

Proof outline: restrict the Green shear at `r = 0`, `ν = -θ` to nonnegative
starting times. Use `KPZErgodicity.indepFun_futureGreen_of_futureNoise` and the
measurable shear action on that restriction to obtain the same product law with
the common initial profile. In the tilted convolution the `y`-dependent
exponential factors cancel, leaving the height correction after taking the
logarithm. Use the common initial value at time zero and determine the path law
by finite evaluations of the resulting fields. -/
theorem height_shear_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ)
    (F : Ω → KPZErgodicity.HeightProfile) (hF : AEMeasurable F P)
    (hF_indep : IndepFun F (KPZInvariance.futureNoise W 0) P)
    (hθ h₀ : Ω → HeightPath)
    (hsol : ∀ᵐ ω ∂P, is_physical_height_with_drift (Z ω) (F ω) θ (hθ ω) ∧
      is_physical_height_with_drift (Z ω) (F ω) 0 (h₀ ω)) :
    IdentDistrib (fun ω => heightInShearedFrame θ (hθ ω))
      (fun ω => heightWithShearCorrection θ (h₀ ω)) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.height_shear_identDistrib_provider P W hW Z hZ θ F hF hF_indep hθ h₀ hsol
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
