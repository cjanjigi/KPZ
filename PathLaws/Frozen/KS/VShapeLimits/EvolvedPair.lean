module

public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightProfile

@[expose] public section

namespace PathLaws.KS

open GreensCDRP KPZErgodicity Set

/-- The pair h = (h₋, h₊) with common physical evolution H
(S, `sec:preliminaries` and `thm:whatcanyouconvergeto`). -/
def evolvedPair (H : PhysicalHeightEvolution) (p : HeightProfile × HeightProfile)
    (s t : ℝ) (hst : s ≤ t) : HeightProfile × HeightProfile :=
  (H (p.1, ⟨(s, t), hst⟩), H (p.2, ⟨(s, t), hst⟩))

end PathLaws.KS

end
