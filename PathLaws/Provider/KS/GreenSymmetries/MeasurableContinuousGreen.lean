module

public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenField
public import KPZErgodicity.Main.Provider.GenericSpeed.GreenLawTransport

@[expose] public section

namespace PathLaws.KS

open MeasureTheory

/-- Auxiliary measurability of the strict-time Green readout used to formulate
`prop:invariances` in Dunlap–Sørensen (lines 984–987). The proof applies
`KPZErgodicity.measurable_physicalGreen`, which establishes measurability by
coordinate evaluations and restores the deterministic heat factor. -/
theorem measurable_continuousGreen_provider : Measurable continuousGreen := by
  simpa [continuousGreen] using KPZErgodicity.measurable_physicalGreen

end PathLaws.KS

end
