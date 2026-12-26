module

public import PathLaws.Polymer.OCY.QWhittakerLimitDefs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

noncomputable section

/-- A real parametrization of the five Mellin–Barnes segments in BCF
`CaCsdef` and `CwPredef`, from bottom to top, with their tangent. -/
def mellinBarnesLine (R δ t : ℝ) : ℂ × ℂ :=
  if t < 0 then ((R : ℂ) + (t - δ : ℝ) * Complex.I, Complex.I)
  else if t < 1 then
    (((R : ℝ) + (1 / 2 - R) * t : ℝ) - (δ : ℂ) * Complex.I, ((1 / 2 - R : ℝ) : ℂ))
  else if t < 2 then
    (1 / 2 + ((2 * (t - 1) - 1) * δ : ℝ) * Complex.I, (2 * δ : ℝ) * Complex.I)
  else if t < 3 then
    (1 / 2 + ((R - 1 / 2) * (t - 2) : ℝ) + (δ : ℂ) * Complex.I, ((R - 1 / 2 : ℝ) : ℂ))
  else ((R : ℂ) + (t - 3 + δ : ℝ) * Complex.I, Complex.I)

/-- BCF `CwPredef` with vertex `ã` and angle `π/8` in the downward
orientation of the contour used in the proof. -/
def qLaplaceContour (a t : ℝ) : ℂ × ℂ :=
  let φ := Real.pi / 8
  ((a + Real.cos φ * |t| : ℝ) - (Real.sin φ * t : ℝ) * Complex.I,
    (if t < 0 then -(Real.cos φ : ℂ) else Real.cos φ) - (Real.sin φ : ℂ) * Complex.I)

/-- The two Mellin–Barnes contour conditions of BCF `CwPredef`. The sector
is centered on the negative real axis and the image lies left of the open V. -/
def qLaplaceContourAdmissible (q : QParameter) (a : ℝ) (R δ : ℝ → ℝ) : Prop :=
  ∀ (r : ℝ), 1 / 2 < R r ∧ 0 < δ r ∧ ∀ t : ℝ,
    let w := (qLaplaceContour a r).1
    let s := (mellinBarnesLine (R r) (δ r) t).1
    let z := Complex.exp ((Real.log q.1 : ℂ) * s) * w
    let p := z - w
    z.re < a + |z.im| / Real.tan (Real.pi / 8) ∧
    |p.im| < -p.re * Real.tan (Real.pi / 4 - Real.pi / 16)

/-- The inner integrand from BCF `PlancherelfredThm` and `gwwprimeeqn`,
at zero drift, including the inner and outer tangents. -/
def qFredholmIntegrand (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (ζ : Iio (0 : ℝ)) (a : ℝ) (R δ : ℝ → ℝ) (r r' t : ℝ) : ℂ :=
  let w := qLaplaceContour a r
  let w' := qLaplaceContour a r'
  let s := mellinBarnesLine (R r) (δ r) t
  let qw := Complex.exp ((Real.log q.1 : ℂ) * s.1) * w.1
  Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1) *
    Complex.exp ((Real.log (-ζ.1) : ℂ) * s.1) *
    Complex.exp ((γ.1 : ℂ) * (qw - w.1)) / (qw - w'.1) *
    (qPochhammerInf q qw / qPochhammerInf q w.1) ^ (N + 1) *
    s.2 * w.2 / (2 * Real.pi * Complex.I) ^ 2

/-- The pulled-back kernel of BCF `PlancherelfredThm` on real parameters. -/
def qFredholmKernel (N : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a : ℝ) (R δ : ℝ → ℝ)
    (_h : ∀ r r', Integrable (qFredholmIntegrand N q γ ζ a R δ r r')) (r r' : ℝ) : ℂ :=
  ∫ t, qFredholmIntegrand N q γ ζ a R δ r r' t

end
end KPZErgodicity.GridTail
end
