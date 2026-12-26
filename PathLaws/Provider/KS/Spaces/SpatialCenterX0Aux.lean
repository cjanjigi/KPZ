module

public import PathLaws.Frozen.KS.Spaces.SpatialCenterPair
public import PathLaws.Frozen.KS.Spaces.Y

@[expose] public section

namespace PathLaws.KS

open Filter
open scoped Topology

/-- From the centering formula (eq. (pidef)) and the slope definition
(eq. (Ythetadef)), Lean derives preservation of a slope by composing with the
finite shift, correcting the denominator, and removing the centered constant. -/
theorem centered_slope_of_shift (l : Filter ℝ) (f : ℝ → ℝ) (a x : ℝ)
    (h : Tendsto (fun y => f y / y) l (nhds a))
    (hs : Tendsto (fun y : ℝ => x + y) l l)
    (hz : Tendsto (fun y : ℝ => x / y) l (nhds 0))
    (hc : Tendsto (fun y : ℝ => f x / y) l (nhds 0))
    (hny : ∀ᶠ y in l, y ≠ 0)
    (hne : ∀ᶠ y in l, x + y ≠ 0) :
    Tendsto (fun y => (f (x + y) - f x) / y) l (nhds a) := by
  have hshift := h.comp hs
  have hratio : Tendsto (fun y : ℝ => 1 + x / y) l (nhds 1) := by
    simpa using tendsto_const_nhds.add hz
  have hcalc := (hshift.mul hratio).sub hc
  have heq : (fun y => (f (x + y) / (x + y)) * (1 + x / y) - f x / y) =ᶠ[l]
      (fun y => (f (x + y) - f x) / y) := by
    filter_upwards [hne, hny] with y hy hy0
    field_simp [hy, hy0]
    ring
  simpa using hcalc.congr' heq

end PathLaws.KS

end
