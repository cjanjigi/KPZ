module

public import PathLaws.Frozen.KS.TiltedShockLaw.GapInverse

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The inverse coordinate is the unique point with gap ζ (S, `eq:dividebyL`, lines 1188–1204). -/
theorem gapInverse_eq_iff_provider {θ : Ioi (0 : ℝ)} (p : X0 θ) (ζ x : ℝ) :
    gapInverse p ζ = x ↔ gap p.1.1 p.1.2 x = ζ :=
  (gapInverse p).symm.symm_apply_eq.trans eq_comm

end PathLaws.KS.TiltedShockLawLocal

end
