module

public import PathLaws.Polymer.OCY.OcyFredholmAsymptotics
public import PathLaws.LastPassage.WeightedAiryFactorization
public import GreensCDRP.Integrable.OcyNarrowWedgeScalingDefs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval BigOperators ENNReal NNReal unitInterval
open Complex (reProdIm)

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY
noncomputable section

/-! Shared definitions for the Borodin–Corwin–Ferrari O’Connell–Yor chain and Astra’s replacement route. -/

/-- The logarithmic coordinates in BCF `imagedef` on the dilated real parameter. -/
def bcfQLogPoint (ε : PositiveTime) (r : ℝ) : ℂ :=
  Complex.log (qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1 /
    (Real.log (qWhittakerQ ε).1 : ℂ)

/-- The radius-q² offset used in Astra §2A. -/
def bcfQScaledOffset (ε : PositiveTime) (r : ℝ) : ℝ := 2 - (bcfQLogPoint ε r).re

/-- The variable detour height in Astra §2A for BCF `CwPredef`. -/
def bcfQScaledHeight (ε : PositiveTime) (r : ℝ) : ℝ :=
  (Real.tan (Real.pi / 8) / 4) * (qWhittakerQ ε).1 /
    ‖(qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1‖

/-- The normalized quotient of BCF `445` and Astra §2B. -/
def bcfQNormalizedProduct (ε : PositiveTime) (r : ℝ) (s : ℂ) : ℂ :=
  let q := qWhittakerQ ε
  let w := (qLaplaceContour q.1 (ε.1 * r)).1
  Complex.exp ((Real.log (1 - q.1) : ℂ) * s) *
    (qPochhammerInf q (w * Complex.exp (-(ε.1 : ℂ) * s)) / qPochhammerInf q w)

/-- The real centered phase of BCF `pwlimits4` in Astra's scaled coordinates. -/
def bcfQCenteredRealPhase (τ ε : PositiveTime) (r : ℝ) (s : ℂ) : ℝ :=
  let w := (qLaplaceContour (qWhittakerQ ε).1 (ε.1 * r)).1
  τ.1 / ε.1 ^ 2 * (ε.1 * s.re + (w * Complex.exp (-(ε.1 : ℂ) * s)).re - w.re)

/-- Compensated q-log summand introduced to derive the convergence used in BCF `pwlimits3` (1090). -/
noncomputable def bcfQGammaLogSummand (ε : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  let f := fun w : ℂ => Complex.log (1 - Complex.exp (-(ε : ℂ) * w))
  let a := (n : ℂ) + 1
  let u := z - 1
  f (a + u) - f a - u * (f (a + 1) - f a)

/-- Compensated Gamma-log summand introduced to derive the convergence used in BCF `pwlimits3` (1090). -/
noncomputable def bcfGammaLogSummand (z : ℂ) (n : ℕ) : ℂ :=
  let a := (n : ℂ) + 1
  let u := z - 1
  Complex.log (a + u) - Complex.log a - u * (Complex.log (a + 1) - Complex.log a)

/-- Reciprocal q-Gamma product in BCF `pwlimits3`. -/
noncomputable def bcfReciprocalQGamma (ε : PositiveTime) (z : ℂ) : ℂ :=
  let q := qWhittakerQ ε
  (qPochhammerInf q (Complex.exp (-(ε.1 : ℂ) * z)) / qPochhammerInf q (q.1 : ℂ)) *
    ((1 : ℂ) - (q.1 : ℂ)) ^ (z - 1)

/-- The fixed inner integrand after the logarithmic substitution of BCF `445`. -/
noncomputable def bcf_ocy_fixedKernelIntegrand (N : ℕ) (ε γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (R d : ℝ) (a : ℂ × ℂ) (t : ℝ) : ℂ :=
  let s := mellinBarnesLine R d t
  let w := Complex.exp (-((ε.1 : ℂ) * a.1))
  let w' := Complex.exp (-((ε.1 : ℂ) * a.2))
  let qw := Complex.exp (-((ε.1 : ℂ) * (a.1 + s.1)))
  let q := qWhittakerQ ε
  Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1) *
    Complex.exp ((Real.log (-ζ.1) : ℂ) * s.1) *
    Complex.exp ((γ.1 : ℂ) * (qw - w)) *
    (qPochhammerInf q qw / qPochhammerInf q w) ^ (N + 1) /
    (qw - w') * s.2 * (w * (-(ε.1 : ℂ))) / (2 * Real.pi * Complex.I) ^ 2

/-- The scaled negative argument of BCF `scalings`. -/
noncomputable def bcfQScaledZeta (N : ℕ) (τ ε u : PositiveTime) : Iio (0 : ℝ) :=
  ⟨qWhittakerZeta N τ ε u, neg_lt_zero.mpr
    (mul_pos (mul_pos (pow_pos ε.2 _) (Real.exp_pos _)) u.2)⟩

/-- The dilated integrand of Astra §2 for BCF `445`, with both tangents. -/
def bcfQScaledIntegrand (N : ℕ) (τ u ε : PositiveTime) (r r' t : ℝ) : ℂ :=
  (ε.1 : ℂ) * qFredholmIntegrand N (qWhittakerQ ε) (qWhittakerGamma τ ε)
    (bcfQScaledZeta N τ ε u) (qWhittakerQ ε).1 (fun x => bcfQScaledOffset ε (x / ε.1))
    (fun x => bcfQScaledHeight ε (x / ε.1)) (ε.1 * r) (ε.1 * r') t

/-- The entry of Astra §2 for BCF `445` with its inner integrability guard. -/
def bcfQScaledKernel (N : ℕ) (τ u ε : PositiveTime)
    (_h : ∀ r r', Integrable (bcfQScaledIntegrand N τ u ε r r')) (r r' : ℝ) : ℂ :=
  ∫ t, bcfQScaledIntegrand N τ u ε r r' t

/-- Arc-length parameter measured from the central segment of BCF `PFeqCwKPZ`.
The outer rays use imaginary-height increments after the circle junction. -/
def bcfSteepChart (θ : Ici (1 : ℝ)) (r : ℝ) : ℂ :=
  let h := Real.sqrt (θ.1 / 2 - 1 / 16)
  let t₀ := Real.arcsin (h / θ.1)
  let j := h + θ.1 * (Real.pi / 2 - t₀)
  let s : ℝ := if r < 0 then -1 else 1
  if |r| ≤ h then (θ.1 - 1 / 4 : ℝ) + (r : ℂ) * Complex.I
  else if |r| ≤ j then
    let t := t₀ + (|r| - h) / θ.1
    (θ.1 : ℂ) * Complex.exp ((s * t : ℝ) * Complex.I)
  else (j - |r| : ℝ) + (s * (θ.1 + |r| - j) : ℝ) * Complex.I

/-- Homotopy chart for the deformation supported by Astra §6. It uses a common
piecewise smooth parameter on the outer homotopy to avoid the singular
imaginary-height derivative at the arc junction. -/
def bcfSteepChartHomotopy (θ : Ici (1 : ℝ)) (a r : ℝ) : ℂ :=
  let w := bcfSteepChart θ r
  let v := (bcfOcyContour (w.im / Real.sin (Real.pi / 8))).1
  (1 - (a : ℂ)) * v + (a : ℂ) * w

/-- The unparametrized Mellin integrand of BCF `kvvprime`. -/
noncomputable def bcfUnparametrizedIntegrand (N : ℕ) (τ u : PositiveTime) (v v' s : ℂ) : ℂ :=
  Complex.Gamma (-s) * Complex.Gamma (1 + s) *
    (Complex.Gamma v / Complex.Gamma (s + v)) ^ (N + 1) *
    Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2)) / (v + s - v')

/-- The pole count for the choice of line in BCF `PFChoiceOfPathZKPZ`. -/
def bcfSteepPoleCount (θ x : ℝ) : ℕ := ⌊θ + 3 / 8 - x⌋₊

/-- The line offset in quarters in BCF `PFChoiceOfPathZKPZ`. -/
def bcfSteepLineIndex (θ x : ℝ) : ℕ := if θ ≤ x + bcfSteepPoleCount θ x then 2 else 1

/-- The clockwise residue contribution of BCF `eq5.11`. -/
def bcfSteepResidue (N : ℕ) (τ u : PositiveTime) (v v' : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * ((Complex.Gamma v / Complex.Gamma ((k : ℂ) + v)) ^ (N + 1) *
    Complex.exp ((Real.log u.1 : ℂ) * k + (τ.1 : ℂ) * (v * k + (k : ℂ) ^ 2 / 2)) /
    (v + (k : ℂ) - v'))

/-- The vertical component after rescaling the BCF `PFeq62` contours by σScale. -/
def bcfSteepVerticalIntegrand (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (σScale : PositiveTime) (r r' y : ℝ) : ℂ :=
  let v := bcfSteepChart θ (σScale.1 * r)
  let v' := bcfSteepChart θ (σScale.1 * r')
  let p := bcfSteepLineIndex θ.1 v.re
  let z : ℂ := (θ.1 + (p : ℝ) / 4 : ℝ) + (σScale.1 * y : ℝ) * Complex.I
  bcfUnparametrizedIntegrand N τ u v v' (z - v) *
    ((σScale.1 : ℂ) * Complex.I) * ((σScale.1 : ℂ) * deriv (bcfSteepChart θ) (σScale.1 * r)) /
      (2 * Real.pi * Complex.I) ^ 2

/-- The residue row of BCF `PFeq62` in the same real parameter as the vertical component. -/
def bcfSteepResidueRow (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (σScale : PositiveTime) (r r' : ℝ) : ℂ :=
  let v := bcfSteepChart θ (σScale.1 * r)
  let v' := bcfSteepChart θ (σScale.1 * r')
  (∑ k ∈ Finset.Icc 1 (bcfSteepPoleCount θ.1 v.re), bcfSteepResidue N τ u v v' k) *
    ((σScale.1 : ℂ) * deriv (bcfSteepChart θ) (σScale.1 * r)) / (2 * Real.pi * Complex.I)

/-- The integrable vertical component and finite residue sum of BCF `PFeq62`. -/
def bcfSteepKernel (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (σScale : PositiveTime) (_h : ∀ r r', Integrable (bcfSteepVerticalIntegrand N τ u θ σScale r r'))
    (r r' : ℝ) : ℂ :=
  (∫ y, bcfSteepVerticalIntegrand N τ u θ σScale r r' y) + bcfSteepResidueRow N τ u θ σScale r r'

/-- Fixed-height homotopy chart for the deformation supported by Astra §6. -/
noncomputable def bcfCutoffHomotopy (θ : Ici (1 : ℝ)) (a y : ℝ) : ℂ :=
  let x₀ := 1 - Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8) * |y|
  let x₁ := (bcfSteepContour θ y).re
  (((1 - a) * x₀ + a * x₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I

/-- Common right-line inner detour used by the deformation supported by Astra §6. -/
def bcfHomotopyIntegrand (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (δ : ℝ) (v v' : ℂ) (t : ℝ) : ℂ :=
  let s := mellinBarnesLine (θ.1 + 1 - v.re) δ t
  bcfUnparametrizedIntegrand N τ u v v' s.1 * s.2 / (2 * Real.pi * Complex.I)

/-- Integrated common right-line detour used by the deformation supported by Astra §6.
The witness gives integrability when both contour arguments lie in `U`; the
definition itself accepts arbitrary contour arguments. -/
def bcfHomotopyKernel (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (δ : ℝ) (U : Set ℂ)
    (_h : ∀ v ∈ U, ∀ v' ∈ U, Integrable (bcfHomotopyIntegrand N τ u θ δ v v'))
    (v v' : ℂ) : ℂ :=
  ∫ t, bcfHomotopyIntegrand N τ u θ δ v v' t

/-- The exponential of the centered phase in BCF `PFeq62`, with the finite
argument included in the phase. -/
def bcfSteepWeight (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ)) (z : ℂ) : ℂ :=
  (Complex.Gamma z / Complex.Gamma θ.1) ^ (N + 1) *
    Complex.exp (-(τ.1 : ℂ) * (z ^ 2 - (θ.1 : ℂ) ^ 2) / 2 -
      (Real.log u.1 : ℂ) * (z - (θ.1 : ℂ)))

end
end KPZErgodicity.GridTail
end
