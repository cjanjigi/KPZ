module

public import KPZHorizon.Provider.SHE.Green.SheGreenReflectionInvariant
public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenField
public import PathLaws.Frozen.KS.GreenSymmetries.SpaceReflectedGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Probability.IdentDistrib

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- Dunlap–Sørensen, `eq:Z_reflect`: the Green field has the law of its spatial reflection.
This follows from the horizon reflection law `thm:Zinvar` and `Zeq`, at temperature one. -/
theorem continuousGreen_spaceReflection_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    IdentDistrib (fun ω => continuousGreen (Z ω)) (fun ω => spaceReflectedGreen (Z ω)) P P := by
  exact KPZHorizon.she_green_reflection_invariant_provider P W hW Z hZ 1 one_pos

end PathLaws.KS

end
