module

public import PathLaws.Polymer.OCY.TodaWhittaker
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY PathLaws.Polymer.SemiDiscrete

noncomputable section

/-- The difference of the row sums in the Givental formula, O’Connell `if`.
The index `N` counts jumps, so the spectral rank is `N + 1`. -/
def whittakerRowIncrement (N : ℕ) (x : TodaState N) (z : TriangleCoordinates N)
    (k : Fin (N + 1)) : ℝ :=
  (∑ i : Fin (k.val + 1), triangleEntry N x z k i) -
    ∑ i : Fin k.val, triangleEntry N x z ⟨k.val - 1, by omega⟩
      ⟨i.val, by change i.val < k.val - 1 + 1; omega⟩

/-- The imaginary-parameter Givental integrand from the definition preceding
BCF `WMdef`, with the accepted `whittakerEnergy`. -/
def whittakerFourierIntegrand (N : ℕ) (x a : TodaState N) (z : TriangleCoordinates N) : ℂ :=
  Complex.exp (Complex.I * (↑(∑ k, a k * whittakerRowIncrement N x z k) : ℂ) -
    (whittakerEnergy N x z : ℂ))

/-- The row-trace difference used in O'Connell `gmy`(3) is continuous in the
upper row and the free triangular coordinates. -/
theorem continuous_whittakerRowIncrement (N : ℕ) (k : Fin (N + 1)) :
    Continuous (fun p : TodaState N × TriangleCoordinates N =>
      whittakerRowIncrement N p.1 p.2 k) := by
  -- Every triangular entry is a coordinate projection.
  have hentry (l : Fin (N + 1)) (i : Fin (l.val + 1)) :
      Continuous (fun p : TodaState N × TriangleCoordinates N => triangleEntry N p.1 p.2 l i) := by
    unfold triangleEntry
    split
    · exact (continuous_apply _).comp continuous_snd
    · exact (continuous_apply _).comp continuous_fst
  -- Take the difference of the two continuous row sums.
  exact (continuous_finsetSum _ fun i _ => hentry k i).sub
    (continuous_finsetSum _ fun _ _ => hentry _ _)

/-- The Givental integrand preceding BCF `WMdef` is jointly continuous. -/
theorem continuous_whittakerFourierIntegrand (N : ℕ) :
    Continuous (fun p : TodaState N × TodaState N × TriangleCoordinates N =>
      whittakerFourierIntegrand N p.1 p.2.1 p.2.2) := by
  -- The phase is a finite sum of spectral coordinates times row increments.
  have hphase : Continuous (fun p : TodaState N × TodaState N × TriangleCoordinates N =>
      ∑ k, p.2.1 k * whittakerRowIncrement N p.1 p.2.2 k) :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (continuous_fst.comp continuous_snd)).mul
        ((continuous_whittakerRowIncrement N k).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  -- The energy is continuous by the accepted differentiability result.
  have henergy : Continuous (fun p : TodaState N × TodaState N × TriangleCoordinates N =>
      whittakerEnergy N p.1 p.2.2) :=
    (contDiff_whittaker_energy N).continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp hphase).const_mul _ |>.sub
      (Complex.continuous_ofReal.comp henergy))

/-- The imaginary phase preceding BCF `WMdef` leaves the zero-drift modulus. -/
theorem norm_whittakerFourierIntegrand (N : ℕ) (x a : TodaState N) (z : TriangleCoordinates N) :
    ‖whittakerFourierIntegrand N x a z‖ = Real.exp (-whittakerEnergy N x z) := by
  -- Only the real part of the exponent contributes to its modulus.
  simp only [whittakerFourierIntegrand, Complex.norm_exp, Complex.sub_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero, zero_sub]

/-- The Givental integral with imaginary spectral parameter, from the
formula preceding BCF `WMdef`. Its modulus is the zero-drift weight. -/
theorem integrable_whittaker_fourier (N : ℕ) (x a : TodaState N) :
    Integrable (whittakerFourierIntegrand N x a) := by
  -- The guarded zero-drift Whittaker value supplies the real majorant.
  have hw : Integrable (fun z : TriangleCoordinates N => Real.exp (-whittakerEnergy N x z)) :=
    (Classical.choose_spec (existsUnique_whittaker_value N x).exists).1
  -- Fix the upper row and spectral parameter in the joint continuity result.
  have hc : Continuous (whittakerFourierIntegrand N x a) :=
    (continuous_whittakerFourierIntegrand N).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  -- The imaginary phase preserves the norm, so the majorant bounds it everywhere.
  apply hw.mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun z => (norm_whittakerFourierIntegrand N x a z).le

/-- O’Connell `sklyanin` in real spectral coordinates, using the reciprocal
Gamma function with its zeros at the poles of Gamma. -/
def sklyaninDensity (N : ℕ) (a : TodaState N) : ℂ :=
  ((2 * Real.pi : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ) : ℝ)⁻¹ *
    ∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j,
      (Complex.Gamma (Complex.I * ((a j - a k : ℝ) : ℂ)))⁻¹

/-- The integrand of the zero-drift entrance transform in BCF `WMdef` and
O’Connell `gmy`(4). -/
def whittakerEntranceIntegrand (N : ℕ) (τ : PositiveTime) (x a : TodaState N) : ℂ :=
  have _h := integrable_whittaker_fourier N x a
  (∫ z, whittakerFourierIntegrand N x a z) *
    (Real.exp (-(τ : ℝ) * (∑ j, (a j) ^ 2) / 2) : ℂ) * sklyaninDensity N a

/-- The zero-drift density `ψ₀ θτ` in BCF `WMdef`. The zero-drift factor
uses the accepted unique guarded Whittaker value. -/
def whittakerEntranceDensity (N : ℕ) (τ : PositiveTime)
    (_h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x)) (x : TodaState N) : ℝ :=
  Classical.choose (existsUnique_whittaker_value N x).exists *
    (∫ a, whittakerEntranceIntegrand N τ x a).re

/-- Extend finite one-sided rows to the environment used by the accepted
`zSd`. Only levels `0, …, N` and times in `[0, τ]` enter the simplex. -/
def ocyBrownianEnvironment (N : ℕ) (B : InputPaths N) : Environment :=
  fun j => ⟨fun t : ℝ => B (Fin.ofNat (N + 1) j.toNat) ⟨max t 0, le_max_right _ _⟩,
    (B _).continuous.comp (continuous_id.max continuous_const |>.subtype_mk _)⟩

/-- The BCF polymer `Zsd` at zero drift and unit temperature, using the
accepted jump-simplex integral `PathLaws.Polymer.SemiDiscrete.zSd`. -/
def ocyPartition (N : ℕ) (τ : PositiveTime) (B : InputPaths N) : ℝ :=
  (zSd (ocyBrownianEnvironment N B) ⟨1, zero_lt_one⟩
    ⟨(0, (N : ℤ)), by positivity⟩ ⟨(0, τ.1), τ.2.le⟩).1

end
end KPZErgodicity.GridTail
end
