module

public import PathLaws.Frozen.KS.ProjectedFeller.Project
public import PathLaws.Frozen.KS.ProjectedFeller.State

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

/-- Proposition 2.1, `prop:projected-feller`: projection fixes every state in `E_g`. -/
theorem project_eq_self_provider
    {N : ℕ} (g : HeightTuple N → Fin N → ℝ) (f : State g) : project g f.1 = f.1 := by
  funext i
  have hi : g f.1 i = 0 := congrFun f.2 i
  simp [project, shift, addHeightConstant, hi]

end PathLaws.KS.ProjectedFeller
end
