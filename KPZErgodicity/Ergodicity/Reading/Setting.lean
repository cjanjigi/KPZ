module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Appendix A and the probability space

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
Definitions for §2 and Appendix A.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading

/-- Hermite coefficient space H of Appendix A. -/
abbrev hermiteSpace := lp (fun _ : ℕ × ℕ => ℝ) 2

/-- Square-integrable real tests on the plane. -/
abbrev planeTests := Lp ℝ 2 (volume : Measure (ℝ × ℝ))

/-- Time and space coordinates in that order. -/
abbrev Plane := ℝ × ℝ

/-- The normalized ground state for the Hermite expansion. -/
def groundHermite (x : ℝ) : ℝ :=
  (Real.pi ^ (1 / 4 : ℝ))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- Hermite function of order n by raising operators. -/
def hermite (n : ℕ) (x : ℝ) : ℝ :=
  (Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ *
    ((fun f : ℝ → ℝ => fun y => y * f y - deriv f y)^[n]) groundHermite x

/-- Product basis on the space-time plane. -/
def planeHermite (i : ℕ × ℕ) (z : Plane) : ℝ := hermite i.1 z.1 * hermite i.2 z.2

/-- Weight for the inclusion of H in L². -/
def hermiteWeight (i : ℕ × ℕ) : ℝ := 4 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 2

/-- The inclusion divides each Hermite coefficient by its weight. -/
def IsInclusion (ι : hermiteSpace →L[ℝ] planeTests) : Prop :=
  ∀ (h : hermiteSpace) (i : ℕ × ℕ),
    Integrable (fun z => ι h z * planeHermite i z) volume ∧
    (∫ z, ι h z * planeHermite i z) = h i / hermiteWeight i

/-- The specified inclusion, bundled with its coefficient formula. -/
abbrev Inclusion := {ι : hermiteSpace →L[ℝ] planeTests // IsInclusion ι}

/-- Generators of the space-time white-noise symmetries. -/
inductive Symmetry where
  /-- Translate time and space. -/
  | shift (s y : ℝ)
  /-- Shear space about a reference time. -/
  | shear (s a : ℝ)
  /-- Reverse time. -/
  | timeReflection
  /-- Reverse space. -/
  | spaceReflection
  /-- Rescale both coordinates by positive factors. -/
  | dilation (α lam : ℝ) (hα : 0 < α) (hlam : 0 < lam)
  /-- Change the sign of the noise. -/
  | negation

/-- Transformation of plane tests, including the dilation factor. -/
def planeAction : Symmetry → (Plane → ℝ) → Plane → ℝ
  | .shift s y, f, (t, x) => f (t + s, x + y)
  | .shear s a, f, (t, x) => f (t, x + a * (t - s))
  | .timeReflection, f, (t, x) => f (-t, x)
  | .spaceReflection, f, (t, x) => f (t, -x)
  | .dilation α lam _ _, f, (t, x) => Real.sqrt (α * lam) * f (α * t, lam * x)
  | .negation, f, z => -f z

/-- The L² maps agree almost everywhere with the plane action. -/
def IsPlaneAction (U : Symmetry → planeTests ≃ₗᵢ[ℝ] planeTests) : Prop :=
  ∀ (q : Symmetry) (f : planeTests), (U q f : Plane → ℝ) =ᵐ[volume] planeAction q f

/-- Isometries implementing the plane transformations. -/
abbrev PlaneActions := {U : Symmetry → planeTests ≃ₗᵢ[ℝ] planeTests // IsPlaneAction U}

/-- Compatibility of the test and L² actions through the inclusion. -/
def IsTestAction (ι : Inclusion) (U : PlaneActions) (R : Symmetry → hermiteSpace ≃L[ℝ]
  hermiteSpace)
  : Prop :=
  ∀ (q : Symmetry) (f : hermiteSpace), ι.val (R q f) = U.val q (ι.val f)

/-- Invertible continuous linear actions on Hermite tests. -/
abbrev TestActions (ι : Inclusion) (U : PlaneActions) :=
  {R : Symmetry → hermiteSpace ≃L[ℝ] hermiteSpace // IsTestAction ι U R}

/-- The strong dual of the Hermite space. -/
abbrev HDual := StrongDual ℝ hermiteSpace

/-- The Borel field of the strong dual before completion. -/
scoped instance instMeasurableSpaceHDual : MeasurableSpace HDual := borel HDual

/-- Pairing of a test function with a distribution. -/
def evaluation (f : hermiteSpace) (φ : HDual) : ℝ := φ f

/-- The characteristic functional specifying the law on the dual. -/
def IsCanonicalLaw (ι : Inclusion) (μ : Measure HDual) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ f : hermiteSpace,
    Integrable (fun φ => Complex.exp (Complex.I * (evaluation f φ : ℂ))) μ ∧
    (∫ φ, Complex.exp (Complex.I * (evaluation f φ : ℂ)) ∂μ) =
      Complex.exp ((-‖ι.val f‖ ^ 2 / 2 : ℝ) : ℂ)

/-- Canonical white-noise probabilities of Appendix A. -/
abbrev CanonicalMeasure (ι : Inclusion) := {μ : Measure HDual // IsCanonicalLaw ι μ}

/-- Completed Borel field on the dual. -/
@[instance_reducible] def completedSigma (μ : Measure HDual) : MeasurableSpace HDual :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace HDual μ))

/-- The completion of the canonical measure. -/
def completedMeasure (μ : Measure HDual) : Measure (NullMeasurableSpace HDual μ) := μ.completion

/-- White noise as a centered Gaussian isometry on the plane. -/
def IsWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) : Prop :=
  (∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Measurable (W f)) ∧
  IsGaussianProcess W P ∧
  (∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Integrable (W f) P ∧ ∫ ω, W f ω ∂P = 0) ∧
  (∀ (a b : ℝ) (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
    ∀ᵐ ω ∂P, W (a • f + b • g) ω = a * W f ω + b * W g ω) ∧
  ∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
    Integrable (fun ω => W f ω * W g ω) P ∧ ∫ ω, W f ω * W g ω ∂P = inner ℝ f g

/-- Subgroup generated by the given noise symmetries. -/
def symmetryGroup {Ω : Type*} [TopologicalSpace Ω]
    (G : Symmetry → Ω ≃ₜ Ω) : Subgroup (Ω ≃ₜ Ω) := Subgroup.closure (Set.range G)

/-- The inverse transformation of Appendix A. -/
def inverseSymmetry : Symmetry → Symmetry
  | .shift s y => .shift (-s) (-y)
  | .shear s a => .shear s (-a)
  | .timeReflection => .timeReflection
  | .spaceReflection => .spaceReflection
  | .dilation α lam hα hlam => .dilation α⁻¹ lam⁻¹ (inv_pos.mpr hα) (inv_pos.mpr hlam)
  | .negation => .negation

/-- The σ-field generated by all measurable null events. -/
@[instance_reducible] def nullSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
  MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}

/-- The full augmented field generated by W. -/
@[instance_reducible] def fullNoiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeTests → Ω → ℝ) : MeasurableSpace Ω :=
  (⨆ f : planeTests, MeasurableSpace.comap (W f) (borel ℝ)) ⊔ nullSigma P

/-- Mixing under successive iterations of one transformation. -/
def IsStronglyMixing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : Ω → Ω) : Prop :=
  IsProbabilityMeasure P ∧ MeasurePreserving G P P ∧
    ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P (A ∩ (G^[n]) ⁻¹' B)) atTop (𝓝 (P A * P B))

/-- The standing probability and symmetry assumptions of §2, including noise mixing. -/
def SatisfiesProbabilitySpaceHypotheses {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] (P : Measure Ω) (W : planeTests → Ω → ℝ) (U : PlaneActions)
    (G : Symmetry → Ω ≃ₜ Ω) : Prop :=
  PolishSpace Ω ∧ borel Ω ≤ ‹MeasurableSpace Ω› ∧ P.IsComplete ∧
  IsProbabilityMeasure P ∧ IsWhiteNoise P W ∧
  (∀ g ∈ symmetryGroup G, MeasurePreserving g P P) ∧
  (∀ (q : Symmetry) (f : planeTests),
    ∀ᵐ ω ∂P, W f (G q ω) = W (U.val (inverseSymmetry q) f) ω) ∧
  ∃ hFW : fullNoiseSigma P W ≤ ‹MeasurableSpace Ω›,
    (∀ g ∈ symmetryGroup G,
      @MeasurePreserving Ω Ω (fullNoiseSigma P W) (fullNoiseSigma P W)
        g (P.trim hFW) (P.trim hFW)) ∧
    (∀ s y : ℝ, (s, y) ≠ (0, 0) →
      @IsStronglyMixing Ω (fullNoiseSigma P W) (P.trim hFW) (G (.shift s y))) ∧
    (∀ s a : ℝ, a ≠ 0 →
      @IsStronglyMixing Ω (fullNoiseSigma P W) (P.trim hFW) (G (.shear s a)))

/-- Transpose action on distributions. -/
def dualPullback (R : hermiteSpace →L[ℝ] hermiteSpace) : HDual →L[ℝ] HDual :=
  (ContinuousLinearMap.compL ℝ hermiteSpace hermiteSpace ℝ).flip R

/-- The dual action of a symmetry through the inverse test map. -/
def dualSymmetry {ι : Inclusion} {U : PlaneActions} (R : TestActions ι U)
    (q : Symmetry) : HDual →L[ℝ] HDual :=
  dualPullback (R.val (inverseSymmetry q)).toContinuousLinearMap

end KPZErgodicity.Reading

end

end
