module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.Mixing.CenteredMixingWeight
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight
public import PathLaws.Provider.KS.Spaces.GaussianCoordinates

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- S `eq:tildeVdef`, lines 2112–2114. -/
theorem weightedV_continuous_provider : Continuous (fun p : Set.Icc (0 : ℝ) 1 ×
    (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz) => weightedV p.1 p.2.1 p.2.2) := by
  -- Pass to positive density coordinates and form the weighted sum.
  have h := PathLaws.Provider.continuous_cicm_weighted_sum (α := Set.Icc (0 : ℝ) 1 × (↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz)) Prod.fst
    (fun p => GreensCDRP.expCKPZ p.2.1) (fun p => GreensCDRP.expCKPZ p.2.2)
    continuous_fst (GreensCDRP.continuous_expCKPZ.comp (continuous_fst.comp continuous_snd))
    (GreensCDRP.continuous_expCKPZ.comp (continuous_snd.comp continuous_snd))
  -- Return to height coordinates through the logarithm.
  exact GreensCDRP.continuous_logCICM.comp h

end PathLaws.KS

end
