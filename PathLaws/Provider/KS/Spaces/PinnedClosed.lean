module

public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.Pinned
import PathLaws.Frozen.KS.Spaces.MemPinnedIff
import GreensCDRP.Topology.CKPZ.ExpLog
import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue
import KPZErgodicity.Frozen.AppendixC.Extension.Profile

@[expose] public section

namespace PathLaws.KS

open scoped PathLaws.KS.SpaceInstances

/-- The slice defined by `eq:CKPZ0def` (lines 812–815) is closed: the transported topology makes zero evaluation continuous, so the slice is its zero singleton preimage. -/
theorem pinned_closed_provider : IsClosed pinned := by
  -- Joint density evaluation is continuous in the density topology.
  have he : Continuous (fun f : ↥GreensCDRP.ckpz => Real.exp (f.1 0)) := by
    have h := KPZErgodicity.AppendixCExtension.continuous_profile_value_provider.comp
      (GreensCDRP.continuous_expCKPZ.prodMk (continuous_const : Continuous fun _ : ↥GreensCDRP.ckpz => (0 : ℝ)))
    simpa only [Function.comp_def, ContinuousMap.coe_mk, GreensCDRP.expCKPZ_apply] using h
  -- Logarithm recovers height evaluation at zero.
  have hv : Continuous (fun f : ↥GreensCDRP.ckpz => f.1 0) := by
    have h := he.log (fun f => (Real.exp_pos (f.1 0)).ne')
    simpa only [Real.log_exp] using h
  -- The pinned slice is the zero singleton preimage by the sealed characterization.
  have hp : pinned = (fun f : ↥GreensCDRP.ckpz => f.1 0) ⁻¹' {0} := by
    ext f
    exact (PathLaws.KS.mem_pinned_iff f)
  rw [hp]
  exact isClosed_singleton.preimage hv

end PathLaws.KS

end
