module

public import PathLaws.LastPassage.AiryWeightedDeterminantDefs

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

/-- The real half-line of the BCF kernel `PFeqKPZ` with its Lebesgue measure
inclusion. The point zero has measure zero. -/
abbrev AiryHalfLine := Ici (0 : ℝ)

/-- The pullback of Lebesgue measure to the half-line of BCF `PFeqKPZ`. -/
def airyHalfLineVolume : Measure AiryHalfLine := Measure.comap Subtype.val volume

instance : SigmaFinite airyHalfLineVolume := by
  refine SigmaFinite.of_map airyHalfLineVolume measurable_subtype_coe.aemeasurable ?_
  rw [airyHalfLineVolume, map_comap_subtype_coe measurableSet_Ici]
  infer_instance

/-- The Airy product integrand in BCF `PFeqKPZ`, using the accepted
`physicalAiryProfile`. -/
def airyHalfLineIntegrand (α : PositiveTime) (b : ℝ) (r r' : AiryHalfLine) (x : ℝ) : ℂ :=
  (airyFermiWeight α b x * PathLaws.physicalAiryProfile (x + r.1) *
    PathLaws.physicalAiryProfile (x + r'.1) : ℝ)

/-- The Airy product kernel in BCF `PFeqKPZ` on its half-line carrier. -/
def airyHalfLineKernel (α : PositiveTime) (b : ℝ)
    (_h : ∀ r r', Integrable (airyHalfLineIntegrand α b r r'))
    (r r' : AiryHalfLine) : ℂ :=
  ∫ x, airyHalfLineIntegrand α b r r' x

/-- The Mellin factor in BCF `PFeqKPZtilde` on the vertical lines of
real parts `-α/4` and `α/4`. -/
def airyMellinFactor (α : PositiveTime) (b w z : ℝ) : ℂ :=
  let σ := (α.1 : ℂ)⁻¹
  let h := σ * ((α.1 / 2 : ℝ) + (z - w : ℝ) * Complex.I)
  σ * Real.pi * Complex.exp (h * (-α.1 * b : ℝ)) / Complex.sin (Real.pi * h)

/-- The integrand of the unperturbed BCF limit `PFeqKPZtilde`, including
`dz / (2πi)` and the outer tangent with `dw / (2πi)`. -/
def airyCdrpContourIntegrand (α : PositiveTime) (b w w' z : ℝ) : ℂ :=
  let w₁ := (-α.1 / 4 : ℝ) + (w : ℂ) * Complex.I
  let w₂ := (-α.1 / 4 : ℝ) + (w' : ℂ) * Complex.I
  let z₁ := (α.1 / 4 : ℝ) + (z : ℂ) * Complex.I
  (-airyMellinFactor α b w z) * Complex.exp ((z₁ ^ 3 - w₁ ^ 3) / 3) /
    (z₁ - w₂) / (2 * Real.pi) ^ 2

/-- The pulled-back contour kernel of BCF `PFeqKPZtilde`. -/
def airyCdrpContourKernel (α : PositiveTime) (b : ℝ)
    (_h : ∀ w w', Integrable (airyCdrpContourIntegrand α b w w')) (w w' : ℝ) : ℂ :=
  ∫ z, airyCdrpContourIntegrand α b w w' z

/-- The integrand of the factor `A` in BCF `PFLemKPZreformuation`,
with the inner contour tangent. -/
def airyContourFactorIntegrand (α : PositiveTime) (b w : ℝ) (r : AiryHalfLine)
    (z : ℝ) : ℂ :=
  let w₁ := (-α.1 / 4 : ℝ) + (w : ℂ) * Complex.I
  let z₁ := (α.1 / 4 : ℝ) + (z : ℂ) * Complex.I
  (-airyMellinFactor α b w z) *
    Complex.exp ((z₁ ^ 3 - w₁ ^ 3) / 3 - (r.1 : ℂ) * z₁) / (2 * Real.pi)

/-- The contour-to-half-line factor `A` in BCF `PFLemKPZreformuation`. -/
def airyContourFactor (α : PositiveTime) (b : ℝ)
    (_h : ∀ w r, Integrable (airyContourFactorIntegrand α b w r)) (w : ℝ) (r : AiryHalfLine) : ℂ :=
  ∫ z, airyContourFactorIntegrand α b w r z

/-- The half-line-to-contour factor `B` in BCF `PFLemKPZreformuation`,
with the outer contour tangent. -/
def airyContourDualFactor (α : PositiveTime) (r : AiryHalfLine) (w : ℝ) : ℂ :=
  Complex.exp ((r.1 : ℂ) * ((-α.1 / 4 : ℝ) + (w : ℂ) * Complex.I)) / (2 * Real.pi)

/-- The Airy factor for the second exchange in the plan, using BCF
`PFeqKPZ` and the accepted `physical_airy_one_time_gram`. -/
def weightedAiryFactor (α : PositiveTime) (b x : ℝ) (r : AiryHalfLine) : ℂ :=
  (Real.sqrt (airyFermiWeight α b x) * PathLaws.physicalAiryProfile (x + r.1) : ℝ)

end
end KPZErgodicity.GridTail
end
