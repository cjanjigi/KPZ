module

public import GreensCDRP.Polymer.PathLaw

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- Expectation of an integrable path test (arXiv:2208.11255v3, lines 441,
457–459 and 489–491). The frozen P2P and M2M Markov declarations and the
M2M interior and boundary continuity declarations carry integrability conditions. -/
noncomputable def guardedPathExpectation {s t : ℝ} (Q : PathLaw s t)
    (F : Path s t → ℝ) (_hF : Integrable F Q.toMeasure) : ℝ :=
  ∫ X, F X ∂Q.toMeasure

/-- The guarded expectation agrees with the existing path expectation for an
integrable test (arXiv:2208.11255v3, line 441). -/
theorem guardedPathExpectation_eq_pathExpectation {s t : ℝ} (Q : PathLaw s t)
    (F : Path s t → ℝ) (hF : Integrable F Q.toMeasure) :
    guardedPathExpectation Q F hF = pathExpectation Q F := rfl

end GreensCDRP
end
