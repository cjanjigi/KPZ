module

public import KPZHorizon.Provider.SHE.Green.SheGreenShiftInvariant
public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenField
public import PathLaws.Frozen.KS.GreenSymmetries.ShiftedGreen

@[expose] public section

/- Reserved provider export: PathLaws.KS.continuousGreen_shift_identDistrib_provider. -/

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The space-time shift in Dunlap–Sørensen, `eq:Z_shift` (lines 989–991),
preserves the law of the whole strict-time field. This is the temperature-one
specialization of `KPZHorizon.she_green_shift_invariant_provider`. -/
theorem continuousGreen_shift_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) (u a : ℝ) :
    IdentDistrib (fun ω => shiftedGreen (Z ω) u a) (fun ω => continuousGreen (Z ω)) P P := by
  simpa [shiftedGreen, continuousGreen] using
    (KPZHorizon.she_green_shift_invariant_provider P W hW Z hZ 1 one_pos u a).symm

end PathLaws.KS

end
