module

public import PathLaws.Frozen.KS.ProjectedFeller.Project
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP Set
open scoped Topology PathLaws.KS.SpaceInstances

/-- The image of the projection is the closed zero set of `g`, Proposition 2.1
(`prop:projected-feller`), with KS-E7 and the ruling for KS-E8. -/
theorem project_range_provider
    {N : ℕ} (D : Submodule ℝ (Fin N → ℝ)) (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (hgc : Continuous g) :
    Set.range (project g) = {f | g f = 0} ∧ IsClosed {f | g f = 0} := by
  constructor
  · ext f
    constructor
    · rintro ⟨u, rfl⟩
      -- Equivariance sends the projection to zero.
      change g (shift u (-g u)) = 0
      rw [hg u (-g u) (D.neg_mem (hD u))]
      exact add_neg_cancel _
    · intro hf
      -- A point in the zero set is fixed by the projection.
      refine ⟨f, ?_⟩
      change shift f (-g f) = f
      rw [show g f = 0 from hf]
      funext i
      apply Subtype.ext
      funext x
      simp [shift, addHeightConstant]
  · -- The zero set is closed by continuity.
    exact isClosed_eq hgc continuous_const

end PathLaws.KS.ProjectedFeller
end
