module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState

@[expose] public section

namespace PathLaws.KS.SpaceInstances

/-- The draft's local topology instance for KPZ heights. -/
noncomputable scoped instance : TopologicalSpace ↥GreensCDRP.ckpz := GreensCDRP.ckpzTopology
/-- The draft's local measurable-space instance for KPZ heights. -/
noncomputable scoped instance : MeasurableSpace ↥GreensCDRP.ckpz := borel _
/-- The draft's local measurable-space instance for pairs of KPZ heights. -/
noncomputable scoped instance : MeasurableSpace (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) := borel _

end PathLaws.KS.SpaceInstances

end
