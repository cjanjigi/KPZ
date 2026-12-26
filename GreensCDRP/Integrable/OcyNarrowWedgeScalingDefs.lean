module

public import PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import GreensCDRP.Frozen.SHE.SheGreen

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

/-- The BCF time from `scalinglimit`, with `N` the jump count. -/
def bcfTime (d : PositiveTime) (N : ℕ) : PositiveTime :=
  ⟨Real.sqrt (d.1 * (N + 1)), Real.sqrt_pos.mpr (mul_pos d.2 (by positivity))⟩

/-- The zero-spike, zero-displacement normalization in BCF `scalinglimit`. -/
def bcfNormalization (d : PositiveTime) (N : ℕ) : ℝ :=
  Real.exp ((N + 1) + (bcfTime d N : ℝ) / 2) *
    ((bcfTime d N : ℝ) / (N + 1)) ^ (N + 1)

/-- The positive BCF argument in `usec3`. -/
def bcfArgument (d S : PositiveTime) (N : ℕ) : PositiveTime :=
  ⟨S.1 * Real.exp (d.1 / 24) / bcfNormalization d N, by
    have hτ := (bcfTime d N).2
    unfold bcfNormalization
    change 0 < _
    exact div_pos (mul_pos S.2 (Real.exp_pos _))
      (mul_pos (Real.exp_pos _) (pow_pos (div_pos hτ (by positivity)) _))⟩

/-- The origin value of the physical partition function, using the accepted
`GreensCDRP.sheGreen` at inverse temperature one. -/
def originShe (d : PositiveTime) (z : GreensCDRP.NormalizedGreenFunction) : ℝ :=
  GreensCDRP.sheGreen z 1 ⟨(0, 0, d.1, 0), d.2⟩

end
end KPZErgodicity.GridTail
end
