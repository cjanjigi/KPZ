module

public import PathLaws.Polymer.OCY.TodaSpectralEntranceDefs
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Filter
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace PathLaws.Whittaker

/-! Definitions for Kozlowski arXiv:1306.4967 and Astra’s corrected Whittaker Plancherel route. -/

noncomputable section

/-- The Gauss–Givental kernel of Kozlowski's `definition noyau integral non trivial transfo U`.
Its equality with the Mellin–Barnes kernel is the downstream Appendix B result. (Interfaces.lean:23.) -/
def giventalIntegral (N : ℕ) (x a : TodaState N) : ℂ :=
  have _hi := integrable_whittaker_fourier N x a
  ∫ z, whittakerFourierIntegrand N x a z

/-- The row sum in Kozlowski, main.tex 969. (Interfaces.lean:28.) -/
def trace {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i, a i

/-- The complex Λ kernel defined by Kozlowski at main.tex 1092–1098. (Interfaces.lean:43.) -/
def lambdaKernel (N : ℕ) (y : ℂ) (x : TodaState (N + 1)) (z : TodaState N) : ℂ :=
  Complex.exp (Complex.I * y * ↑(trace x - trace z) -
    ↑(∑ j : Fin (N + 1), (Real.exp (z j - x j.castSucc) + Real.exp (x j.succ - z j))))

/-- Range of the entries in a nonempty spatial row, Astra (L). (Interfaces.lean:48.) -/
def rowSpan {N : ℕ} (x : TodaState N) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty x) - (Finset.univ.inf' Finset.univ_nonempty x)

/-- Sum of exponential half-gaps in Astra (L). (Interfaces.lean:52.) -/
def rowGaps (N : ℕ) (x : TodaState (N + 1)) : ℝ :=
  ∑ j : Fin (N + 1), Real.exp ((x j.succ - x j.castSucc) / 2)

/-- The Whittaker measure on the full spectral space in Kozlowski's
`definition mesure Sklyanin`, divided by the rank factorial. (Interfaces.lean:83.) -/
def sklyaninMeasure (N : ℕ) : Measure (TodaState N) :=
  volume.withDensity (fun a => ENNReal.ofReal (sklyaninDensity N a).re)

/-- Unnormalized density in Astra §1, with the paired factors continued across walls. (Interfaces.lean:87.) -/
def rho {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∏ j, ∏ k ∈ Finset.univ.filter (j < ·),
    ((a k - a j) * Real.sinh (Real.pi * (a k - a j)) / Real.pi)

/-- Smooth compact spectral tests with symmetry in the spectral row, used in Kozlowski,
main.tex 2310–2392. (Interfaces.lean:106.) -/
def spectralTest (N : ℕ) (f : TodaState N → ℂ) : Prop :=
  HasCompactSupport f ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
    ∀ (σ : Equiv.Perm (Fin (N + 1))) a, f (fun i => a (σ i)) = f a

/-- Smooth compact product tests with symmetry in the spectral row, as in Kozlowski's
`Prop charactere isometrique J`. (Interfaces.lean:111.) -/
def productTest (N : ℕ) (f : TodaState N × ℝ → ℂ) : Prop :=
  HasCompactSupport f ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
    ∀ (σ : Equiv.Perm (Fin (N + 1))) a t, f ((fun i => a (σ i)), t) = f (a, t)

/-- Product measure for Kozlowski's (S_n) and (J_n). (Interfaces.lean:116.) -/
def spectralProduct (N : ℕ) : Measure (TodaState N × ℝ) :=
  (sklyaninMeasure N).prod volume

/-- Rectangular Gamma product in Kozlowski's `definition fct Whittaker par Mellin-Barnes`. (Interfaces.lean:120.) -/
def gammaProduct {n m : ℕ} (α : ℝ) (b : Fin n → ℝ) (a : Fin m → ℝ) : ℂ :=
  ∏ i, ∏ j, Complex.Gamma ((α : ℂ) + Complex.I * ↑(b i - a j))

/-- Kozlowski's spectral-to-spatial transform U_N on the domain of absolute convergence,
with the rank factorial absorbed into the measure. (Interfaces.lean:150.) -/
def synthesis (N : ℕ) (g : TodaState N → ℂ)
    (_hg : ∀ x, Integrable (fun a => giventalIntegral N x a * g a) (sklyaninMeasure N))
    (x : TodaState N) : ℂ :=
  ∫ a, giventalIntegral N x a * g a ∂sklyaninMeasure N

/-- The normalized Gustafson numerator, in `ecriture integrale Gustafsen`. (Interfaces.lean:192.) -/
def gustafsonNumerator {n r s : ℕ} (A : Fin r → ℂ) (B : Fin s → ℂ) (w : Fin n → ℝ) : ℂ :=
  ∏ j, (∏ a, Complex.Gamma (A a + Complex.I * w j)) *
    (∏ b, Complex.Gamma (B b - Complex.I * w j))

/-- The Gamma quotient in Gustafson Thm. 5.1, Kozlowski's `ecriture integrale Gustafsen`. (Interfaces.lean:221.) -/
def gustafsonValue {r : ℕ} (A B : Fin r → ℂ) : ℂ :=
  (∏ j, ∏ k, Complex.Gamma (A j + B k)) / Complex.Gamma (∑ j, (A j + B j))

/-- A pole is on the prescribed side of an oriented separating contour in Kozlowski's
`ecriture integrale Gustafsen`. The index is given by closing at infinity in that half-plane. (Interfaces.lean:245.) -/
def gustafsonPoleSide (c : ℝ → ℂ) (p : ℂ) (side : ℝ) : Prop :=
  (∀ t, c t ≠ p) ∧
  (∀ R > 0, IntervalIntegrable (fun t => deriv c t / (c t - p)) volume (-R) R) ∧
  Tendsto (fun R : ℝ => ∫ t in -R..R, deriv c t / (c t - p)) atTop
    (𝓝 (Complex.I * ↑(Real.pi * side)))

/-- Sum of pairwise spectral distances in Astra (5). (Interfaces.lean:301.) -/
def spectralDistance {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), |a j - a k|

/-- Truncated Baxter kernel in Kozlowski's `Proposition calcul relation echange operateur L cal`. (Interfaces.lean:315.) -/
def baxterKernel (N : ℕ) (y : ℂ) (x τ : TodaState N) : ℂ :=
  Complex.exp (Complex.I * y * ↑(trace x - trace τ) -
    ↑((∑ j, Real.exp (τ j - x j)) +
      ∑ j : Fin N, Real.exp (x j.succ - τ j.castSucc)))

/-- The ℏ = 1 recurrence integrand in Kozlowski's `definition fct Whittaker par Mellin-Barnes`
after parametrizing the shifted contour by w = b − iα. The reciprocal Gamma product and rank
normalization are supplied by `sklyaninMeasure`; equality with the Gauss–Givental kernel is the
downstream Appendix B result. (Interfaces.lean:351.) -/
def mellinBarnesIntegrand (N : ℕ) (x : TodaState N) (t : ℝ)
    (a : TodaState (N + 1)) (α : ℝ) (b : TodaState N) : ℂ :=
  Complex.exp (↑(α * (trace x - (N + 1 : ℝ) * t)) +
    Complex.I * ↑(t * (trace a - trace b))) *
    giventalIntegral N x b * gammaProduct α b a

/-- Vandermonde product in Astra (14), with the larger index first in each difference. (Interfaces.lean:422.) -/
def vandermonde {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∏ j, ∏ k ∈ Finset.univ.filter (j < ·), (a k - a j)

/-- The Fourier convention used in Astra (17)–(18), on the absolute-integral domain. (Interfaces.lean:441.) -/
def boundaryFourierIntegrand {n : ℕ} (B : (Fin n → ℝ) → ℂ) (v d : Fin n → ℝ) : ℂ :=
  B d * Complex.exp (-Complex.I * ↑(∑ j, v j * d j))

/-- The guarded Fourier integral in Astra (17)–(18). (Interfaces.lean:445.) -/
def boundaryFourier {n : ℕ} (B : (Fin n → ℝ) → ℂ)
    (_hB : ∀ v, Integrable (boundaryFourierIntegrand B v)) (v : Fin n → ℝ) : ℂ :=
  ∫ d, boundaryFourierIntegrand B v d

/-- Positive-regulator integrand for the spectral slice transform in Astra (S). (Interfaces.lean:492.) -/
def sliceIntegrand (N : ℕ) (F : TodaState (N + 1) → ℂ) (α : ℝ)
    (w : TodaState N) (t : ℝ) (a : TodaState (N + 1)) : ℂ :=
  Complex.exp (Complex.I * ↑(t * trace a)) * F a * gammaProduct α w a

/-- Regularized spectral slice on its absolute-integral domain, Astra (S). (Interfaces.lean:497.) -/
def sliceTransform (N : ℕ) (F : TodaState (N + 1) → ℂ) (α : ℝ)
    (_h : ∀ w t, Integrable (sliceIntegrand N F α w t) (sklyaninMeasure (N + 1)))
    (p : TodaState N × ℝ) : ℂ :=
  ∫ a, sliceIntegrand N F α p.1 p.2 a ∂sklyaninMeasure (N + 1)

/-- Trace chart used on the second row of the mixed spectral slice pairing, Astra (19). (Interfaces.lean:503.) -/
def equalTraceRow (N : ℕ) (a : TodaState (N + 1)) (b : TodaState N) : TodaState (N + 1) :=
  Fin.snoc b (trace a - trace b)

/-- Regularized (J^+) integrand in Kozlowski's `Prop charactere isometrique J`, normalized
as in Astra (J). (Interfaces.lean:547.) -/
def jIntegrand (N : ℕ) (R : TodaState N × ℝ → ℂ) (α : ℝ)
    (w : TodaState (N + 1)) (p : TodaState N × ℝ) : ℂ :=
  R p * Complex.exp (Complex.I * ↑(p.2 * trace w)) * gammaProduct α w p.1

/-- The regularized (J^+) transform on its absolute-integral domain, Astra (J). (Interfaces.lean:552.) -/
def jTransform (N : ℕ) (R : TodaState N × ℝ → ℂ) (α : ℝ)
    (_h : ∀ w, Integrable (jIntegrand N R α w) (spectralProduct N)) (w : TodaState (N + 1)) : ℂ :=
  ∫ p, jIntegrand N R α w p ∂spectralProduct N

/-- Positive spectral cutoff from Astra's proof of (25), on (L>0). (Interfaces.lean:571.) -/
def jWeight (N : ℕ) (L : ℝ) (_hL : 0 < L) (w : TodaState (N + 1)) : ℝ :=
  ∏ j, (‖Complex.Gamma ((L : ℂ) + Complex.I * w j)‖ / ‖Complex.Gamma L‖)^2

/-- Beta density on log-odds coordinates in Astra's proof of (25), on (L>0). (Interfaces.lean:575.) -/
def jBeta (L : ℝ) (_hL : 0 < L) (u : ℝ) : ℝ :=
  (Complex.Gamma (2 * (L : ℂ)) / Complex.Gamma L ^ 2).re *
    Real.rpow (2 * Real.cosh (u / 2)) (-2 * L)

/-- Smooth part of the weighted boundary pairing in Astra (25). (Interfaces.lean:580.) -/
def jAmp (N : ℕ) (L α : ℝ) (b b' : TodaState N) (u : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(u / 2 * (trace b + trace b'))) *
    ((2 * Real.cosh (u / 2) : ℝ) : ℂ)^
      (-↑(2 * (N + 1 : ℝ) * α) - Complex.I * ↑(trace b' - trace b)) *
    ∏ j, Complex.Gamma (↑(L + α) - Complex.I * b j) *
      Complex.Gamma (↑(L + α) + Complex.I * b' j) / Complex.Gamma L ^ 2

/-- Nonsingular replacement for the weight of Kozlowski Appendix C, Astra (C). (Interfaces.lean:625.) -/
def appendixCWeight (η : ℝ) (_hη : 0 < η) (s : ℝ) : ℝ :=
  (Real.sqrt (s^2 + η^2) * (Real.log (2 + s^2 + η^2))^2)⁻¹

/-- Spectral (L^2) permutation fixed points in Kozlowski's symmetric range statement. (Interfaces.lean:647.) -/
def SymmetricLp (N : ℕ) (g : Lp ℂ 2 (sklyaninMeasure N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin (N + 1)), (fun a => g (fun i => a (σ i))) =ᵐ[sklyaninMeasure N] fun a => g a

/-- The lower product permutation fixed points in Astra (26). (Interfaces.lean:651.) -/
def SymmetricProductLp (N : ℕ) (g : Lp ℂ 2 (spectralProduct N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin (N + 1)),
    (fun p => g ((fun i => p.1 (σ i)), p.2)) =ᵐ[spectralProduct N] fun p => g p

/-- The guarded positive-phase V_N of Kozlowski's `definition transformation VN`, the spectral
reflection of the adjoint under the adopted normalization. (Interfaces.lean:743.) -/
def whittakerTransform (N : ℕ) (f : TodaState N → ℂ)
    (_hf : ∀ a, Integrable (fun x => f x * giventalIntegral N x a) volume)
    (a : TodaState N) : ℂ :=
  ∫ x, f x * giventalIntegral N x a

/-- The real-input positive-phase transform consumed by the OCY cutoff probe, O'Connell `u`. (Interfaces.lean:779.) -/
def whittakerTransformReal (N : ℕ) (f : TodaState N → ℝ)
    (_hf : ∀ a, Integrable (fun y => (f y : ℂ) * giventalIntegral N y a))
    (a : TodaState N) : ℂ :=
  ∫ y, (f y : ℂ) * giventalIntegral N y a

end
end PathLaws.Whittaker
