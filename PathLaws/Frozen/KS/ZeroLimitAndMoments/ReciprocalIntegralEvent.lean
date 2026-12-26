module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianIntervalIntegral

@[expose] public section

open Set

namespace PathLaws.KS

/-- The reciprocal integral event in `lem:R1moments`, S 2608–2612. -/
def reciprocalIntegralEvent {Ω : Type*} (B : Ω → C(ℝ, ℝ))
    (lambda : Ioi (0 : ℝ)) (x : ℝ) : Set Ω :=
  {ω | x < (brownianIntervalIntegral lambda (B ω)).val⁻¹}

end PathLaws.KS

end
