module

public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGap
import PathLaws.Frozen.KS.Spaces.SpatialCenterContinuous
import PathLaws.Provider.KS.TiltedShockLaw.Instances
import all PathLaws.Provider.KS.TiltedShockLaw.ContinuousGap

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- Offset shock centering is jointly Borel (S, `eq:piShdef`, lines 1147–1154 and 1188–1192). -/
theorem measurable_shockCenterAtGap_provider (θ : Ioi (0 : ℝ)) :
    Measurable (fun p : X0 θ × ℝ => shockCenterAtGap θ p.1 p.2) := by
  have hp := measurable_subtype_coe.comp (measurable_fst : Measurable (Prod.fst : X0 θ × ℝ → _))
  have hb : Measurable (fun p : X0 θ × ℝ => gapInverse p.1 p.2) := by
    refine measurable_of_Iio fun x => ?_
    have hg : Measurable (fun p : X0 θ × ℝ => gap p.1.1.1 p.1.1.2 x) :=
      continuous_gap.measurable.comp (hp.prodMk measurable_const)
    convert measurableSet_lt measurable_snd hg using 1
    ext p
    change gapInverse p.1 p.2 < x ↔ p.2 < (gapInverse p.1).symm x
    simpa only [OrderIso.symm_apply_apply] using
      ((gapInverse p.1).symm.lt_iff_lt (x := gapInverse p.1 p.2) (y := x)).symm
  have hc : Continuous (Function.uncurry spatialCenterPair) :=
    (spatialCenter_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (spatialCenter_continuous.comp (continuous_fst.prodMk continuous_snd.snd))
  exact (hc.measurable.comp (hb.prodMk hp)).subtype_mk

end PathLaws.KS.TiltedShockLawLocal

end
