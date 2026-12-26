module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceDefs

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

/-- The outer BCF contour in `CaCsdef`, with vertex one and angle π/8,
parametrized in the direction of increasing imaginary part. -/
def bcfOcyContour (r : ℝ) : ℂ × ℂ :=
  let φ := Real.pi / 8
  ((1 - Real.cos φ * |r| : ℝ) + (Real.sin φ * r : ℝ) * Complex.I,
    (if r < 0 then (Real.cos φ : ℂ) else -(Real.cos φ : ℂ)) +
      (Real.sin φ : ℂ) * Complex.I)

/-- The zero-drift BCF `kvvprime` integrand on `CaCsdef`, with an inner
detour of height `tan(π/8)/4` and both normalized tangents. -/
def bcfOcyIntegrand (N : ℕ) (τ u : PositiveTime) (r r' t : ℝ) : ℂ :=
  let v := bcfOcyContour r
  let v' := bcfOcyContour r'
  let s := mellinBarnesLine (2 - v.1.re) (Real.tan (Real.pi / 8) / 4) t
  Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1) *
    (Complex.Gamma v.1 / Complex.Gamma (s.1 + v.1)) ^ (N + 1) *
    Complex.exp ((Real.log u.1 : ℂ) * s.1 +
      (τ.1 : ℂ) * (v.1 * s.1 + s.1 ^ 2 / 2)) /
    (v.1 + s.1 - v'.1) * s.2 * v.2 / (2 * Real.pi * Complex.I) ^ 2

/-- The pulled-back zero-drift BCF kernel `kvvprime`. -/
def bcfOcyKernel (N : ℕ) (τ u : PositiveTime)
    (_h : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r')) (r r' : ℝ) : ℂ :=
  ∫ t, bcfOcyIntegrand N τ u r r' t

/-- The inverse of BCF's `σ` in `2.18def` at physical duration `d`. -/
def bcfAiryScale (d : PositiveTime) : PositiveTime :=
  ⟨(d.1 / 2) ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos (div_pos d.2 (by norm_num)) _⟩

/-- BCF `PFeqKPZ`: the Fermi threshold with `S = exp(-α b)`. -/
def bcfAiryThreshold (d S : PositiveTime) : ℝ :=
  -Real.log S.1 / (bcfAiryScale d : ℝ)

end
end KPZErgodicity.GridTail
end
