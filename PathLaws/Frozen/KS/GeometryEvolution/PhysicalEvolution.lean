module

public import PathLaws.Frozen.KS.GeometryEvolution.HasUniquePhysicalEvolution

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- The guarded physical height evolution `h(t, ·)` with initial profile `f` at time
`s`, in Dunlap–Sørensen, `eq:KPZ` as used in `sec:preliminaries` (lines 859–874).
On the diagonal it returns `f`. At strictly ordered times the sealed solution
certificate supplies integrability, positivity, and admissibility of the logarithm. -/
noncomputable def physicalEvolution (z : NormalizedGreenFunction)
    (hz : HasUniquePhysicalEvolution z) :
    PhysicalHeightEvolution :=
  fun (f, st) =>
    if hst : st.1.1 < st.1.2 then
      ⟨fun x => Real.log (∫ y, physicalGreen z st.1.2 x st.1.1 y hst * Real.exp (f.1 y)),
        by
          obtain ⟨H, hH⟩ := hz.exists
          have hprofile : (H (f, st)).1 = _ :=
            funext fun x => (hH.2.1 f st.1.1 st.1.2 hst x).2.2
          rw [← hprofile]
          exact (H (f, st)).2⟩
    else f

end PathLaws.KS

end
