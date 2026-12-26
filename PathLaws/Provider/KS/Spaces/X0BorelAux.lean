module

public import PathLaws.Provider.KS.Spaces.XBorelAux

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped PathLaws.KS.SpaceInstances

/-- S asserts the Borel property for `eq:Xthetadef` at lines 850–855 without proof.
The strict-difference event is measurable by `OpenMathHelpers.x_borel_measurableSet_strictMono`. -/
theorem measurableSet_ckpz_strictMono_difference :
    MeasurableSet {p : ↥ckpz × ↥ckpz | StrictMono (fun x : ℝ => p.2.1 x - p.1.1 x)} := by
  let _ : BorelSpace (↥ckpz × ↥ckpz) := ⟨rfl⟩
  apply OpenMathHelpers.x_borel_measurableSet_strictMono
  · intro p
    exact p.2.2.1.sub p.1.2.1
  · intro q
    exact (((continuous_height_eval q).comp continuous_snd).sub
      ((continuous_height_eval q).comp continuous_fst)).measurable

end PathLaws.KS

end
