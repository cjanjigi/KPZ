module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.PNat.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.KernelLemmas
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.Monotone

/-! # Heat kernels, white noise and Brownian paths

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
The stochastic heat equation (SHE) uses the same space-time white noise W at all
temperatures. Time runs from s to t. Zₛ(z, β) denotes the kernel.
The completed canonical space is used for the original-noise Busemann process.
The errata keys refer to campaigns/kpz-horizon/ERRATA.md.

| Source | Lean |
| --- | --- |
| §3.1, Green field | IsNormalizedGreenField, sheGreen |
| Theorem 3.1 | GreenModel |
| Theorem 3.2 | CanonicalMeasure, completedMeasure |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- The heat kernel ρ, extended by zero on nonpositive durations. -/
def heat (t x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) *
    Set.indicator (Set.Ioi 0) (fun _ => 1) t

/-- The endpoints (s,y,t,x) of a time interval s ≤ t. -/
def timeOrderedQuadruples : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.1 ≤ p.2.2.1}

/-- A sample of the continuous normalized kernel, including the time diagonal. -/
abbrev NormalizedGreenFunction := C(↥timeOrderedQuadruples × ℝ, ℝ)
/-- A normalized Green function for each sample. -/
abbrev NormalizedGreenField (Ω : Type*) := Ω → NormalizedGreenFunction
/-- Evaluation of the normalized kernel, including the time diagonal. -/
def normalizedGreen (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s ≤ t) : ℝ :=
  z (⟨(s, y, t, x), h⟩, β)
/-- The Green function Z obtained by restoring the heat factor. -/
def greenFunction (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t) : ℝ :=
  heat (t - s) (x - y) * normalizedGreen z β s y t x h.le

/-- The nonnegative convolution of an initial measure with the Green kernel. -/
def superposition (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β s t x : ℝ) (h : s < t)
    (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) ∂μ

/-- Positive a.e. measurable data with finite Gaussian-weighted mass at every scale. -/
def IsSheInitialData (f : ℝ → ℝ) : Prop :=
  AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧
    ∀ a : ℝ, 0 < a → Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * f x)

/-- The SHE value with integrability, positive finite mass and both integral formulas. -/
def SheSolutionValue (z : NormalizedGreenFunction)
    (β s t y : ℝ) (hst : s < t) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  IsSheInitialData f ∧
    let μ := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))
    0 < superposition z β s t y hst μ ∧
    superposition z β s t y hst μ < ⊤ ∧
    Integrable (fun x => greenFunction z β s x t y hst * f x) ∧
    0 < v ∧
    v = (superposition z β s t y hst μ).toReal ∧
    v = ∫ x : ℝ, greenFunction z β s x t y hst * f x

/-- The inverse temperature β of the KPZ horizon is strictly positive. -/
abbrev PositiveTemperature := {β : ℝ // 0 < β}

/-- The normalized SHE divides each evolved profile by its strictly positive origin value. -/
def IsNormalizedSheBoundary (z : NormalizedGreenFunction)
    (β : PositiveTemperature) (t : ℝ) (ht : 0 < t) {k : ℕ}
    (f U : C(ℝ, Fin k → ℝ)) : Prop :=
  ∃ A : C(ℝ, Fin k → ℝ),
    (∀ (i : Fin k) (y : ℝ),
      SheSolutionValue z β.1 0 t y ht (fun x => f x i) (A y i)) ∧
    (∀ i : Fin k, 0 < A 0 i) ∧
    ∀ (y : ℝ) (i : Fin k), U y i = A y i / A 0 i

/-- The endpoint space for Z with strictly increasing times. -/
def strictTimeOrderedQuadruples : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 < p.2.2.1}

/-- The continuous Green function Z at fixed inverse temperature. -/
def sheGreen (z : NormalizedGreenFunction) (β : ℝ) :
    C(↥strictTimeOrderedQuadruples, ℝ) where
  toFun p := greenFunction z β p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2
  continuous_toFun := by
    change Continuous (fun p : ↥strictTimeOrderedQuadruples =>
      heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) *
        z (⟨p.1, (show p.1.1 < p.1.2.2.1 from p.2).le⟩, β))
    have hheat : (fun p : ↥strictTimeOrderedQuadruples =>
        heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) =
        (fun p => (Real.sqrt (2 * Real.pi * (p.1.2.2.1 - p.1.1)))⁻¹ *
          Real.exp (-((p.1.2.2.2 - p.1.2.1) ^ 2) /
            (2 * (p.1.2.2.1 - p.1.1)))) := by
      funext p
      rw [heat, Set.indicator_of_mem
        (show p.1.2.2.1 - p.1.1 ∈ Set.Ioi 0 from sub_pos.mpr p.2), mul_one]
    change Continuous ((fun p : ↥strictTimeOrderedQuadruples => heat
      (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) *
        (fun p : ↥strictTimeOrderedQuadruples =>
          z (⟨p.1, (show p.1.1 < p.1.2.2.1 from p.2).le⟩, β)))
    rw [hheat]
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact Continuous.inv₀ (by fun_prop) (fun p =>
        (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos)
          (sub_pos.mpr p.2))).ne')
    · exact Real.continuous_exp.comp (Continuous.div (by fun_prop) (by fun_prop)
        (fun p => (mul_pos two_pos (sub_pos.mpr p.2)).ne'))
    · exact z.continuous.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk
        continuous_const)

scoped notation "Zₛ(" z ", " β ")" => sheGreen z β

/-- Convergence of the Wiener chaos series in L². -/
def HasChaosSeriesSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β : ℝ) (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ) (V : Lp ℝ 2 P) : Prop :=
  ∃ g : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
    (∀ k : ℕ, 1 ≤ k → (g k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] f k) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) atTop (𝓝 V)

/-- Products on pairwise disjoint boxes characterize the multiple Wiener integral. -/
def IsMultipleWienerIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (A : Fin k → Set (ℝ × ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (hAf : ∀ i, volume (A i) ≠ ∞) (hAp : volume (Set.univ.pi A) ≠ ∞),
    Pairwise (Function.onFun Disjoint A) →
    (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω

/-- The product of heat kernels along the k intermediate points in the chaos expansion. -/
def chaosDensity (k : ℕ) (s x t y : ℝ) (p : Fin k → ℝ × ℝ) : ℝ :=
  let q : Fin (k + 2) → ℝ × ℝ := Fin.cons (s, x) (Fin.snoc p (t, y))
  ∏ i : Fin (k + 1),
    heat ((q i.succ).1 - (q (Fin.castSucc i)).1) ((q i.succ).2 - (q (Fin.castSucc i)).2)

/-- The normalized Green field, including its values at equal times and β = 0. -/
def IsNormalizedGreenField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) :
    Prop :=
  Measurable Z ∧
  ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
    (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
    ∀ (s y t x β : ℝ) (h : s ≤ t),
      (s < t → ∃ V : Lp ℝ 2 P,
        HasChaosSeriesSum P I β (fun k q => chaosDensity k s y t x q / heat (t - s) (x - y)) V ∧
        (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V ω) ∧
      (s = t → ∀ᵐ ω ∂P, Z ω (⟨(s, y, t, x), h⟩, β) = 1) ∧
      (β = 0 → ∀ᵐ ω ∂P, Z ω (⟨(s, y, t, x), h⟩, β) = 1)

/-- The σ-field generated by measurable P-null sets. -/
@[instance_reducible]
def nullSigmaAlgebra {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}

/-- The L² test functions supported on a nondegenerate time band. -/
def timeBandL2 (band : {p : EReal × EReal // p.1 < p.2}) :
    Set (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :=
  {f | ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (p.1 : EReal) ∉ Set.Icc band.1.1 band.1.2 → f p = 0}

/-- The σ-field of W on a time band together with all measurable null events. -/
@[instance_reducible]
def noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (a b : EReal) (hab : a < b) :
    MeasurableSpace Ω :=
  (⨆ f ∈ timeBandL2 ⟨(a, b), hab⟩, MeasurableSpace.comap (W f) inferInstance) ⊔
    nullSigmaAlgebra P

/-- Space-time white noise with Lebesgue covariance. -/
def IsSpaceTimeWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) : Prop :=
  (∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Measurable (W f)) ∧
  IsGaussianProcess W P ∧
  (∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Integrable (W f) P ∧ ∫ ω, W f ω ∂P = 0) ∧
  (∀ (a b : ℝ) (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
    ∀ᵐ ω ∂P, W (a • f + b • g) ω = a * W f ω + b * W g ω) ∧
  ∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
    Integrable (fun ω => W f ω * W g ω) P ∧ ∫ ω, W f ω * W g ω ∂P = inner ℝ f g

/-- A random field W indexed by square-integrable time-space functions. -/
abbrev SpaceTimeNoise (Ω : Type*) := Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ

/-- Theorem 3.1 uses the SHE Green field driven by W at a fixed inverse temperature β > 0. -/
structure GreenModel (Ω : Type*) [MeasurableSpace Ω] where
  /-- The law on the sample space. -/
  P : Measure Ω
  /-- The law has mass one. -/
  probability : IsProbabilityMeasure P
  /-- The driving noise W. -/
  W : SpaceTimeNoise Ω
  /-- W is space-time white noise under P. -/
  whiteNoise : IsSpaceTimeWhiteNoise P W
  /-- The normalized field from which Zₛ restores the heat factor. -/
  Z : NormalizedGreenField Ω
  /-- The field solves the normalized SHE driven by W. -/
  greenField : IsNormalizedGreenField P W Z
  /-- The inverse temperature β. -/
  β : ℝ
  /-- The inverse temperature is positive. -/
  positive : 0 < β

/-- Square-integrable real functions on the time-space plane. -/
abbrev PlaneL2 : Type := Lp ℝ 2 (volume : Measure (ℝ × ℝ))

/-- The test space consists of square-summable Hermite coefficients. -/
abbrev TestSpace : Type := lp (fun _ : ℕ × ℕ => ℝ) 2

/-- A time-space point (t,x). -/
abbrev SpaceTime := ℝ × ℝ

/-- The lowest Hermite mode on the real line. -/
def groundHermite (x : ℝ) : ℝ :=
  (Real.pi ^ (1 / 4 : ℝ))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- Hermite functions obtained by iterating the raising operator. -/
def hermite (n : ℕ) (x : ℝ) : ℝ :=
  (Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ *
    ((fun f : ℝ → ℝ => fun y => y * f y - deriv f y)^[n]) groundHermite x

/-- Product of the time and space Hermite modes. -/
def planeHermite (i : ℕ × ℕ) (z : SpaceTime) : ℝ := hermite i.1 z.1 * hermite i.2 z.2

/-- The weight in the embedding of Hermite coefficients in L². -/
def hermiteWeight (i : ℕ × ℕ) : ℝ := 4 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 2

/-- The inclusion sends each Hermite coordinate to the mode divided by its weight. -/
def IsInclusion (ι : TestSpace →L[ℝ] PlaneL2) : Prop :=
  ∀ (h : TestSpace) (i : ℕ × ℕ),
    Integrable (fun z => ι h z * planeHermite i z) volume ∧
    (∫ z, ι h z * planeHermite i z) = h i / hermiteWeight i

/-- An inclusion ι with its defining coefficient formula. -/
abbrev Inclusion := {ι : TestSpace →L[ℝ] PlaneL2 // IsInclusion ι}

/-- The continuous dual of the Hilbert space of Hermite coefficients. -/
abbrev HDual := StrongDual ℝ TestSpace

/-- The pairing of a test vector with a noise sample. -/
def evaluation (f : TestSpace) (φ : HDual) : ℝ := φ f

instance instMeasurableSpaceHDual : MeasurableSpace HDual := borel HDual

instance instBorelSpaceHDual : BorelSpace HDual := ⟨rfl⟩

/-- The Gaussian law with characteristic functional prescribed by the inclusion. -/
def IsCanonicalLaw (ι : Inclusion) (μ : Measure HDual) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ f : TestSpace,
    Integrable (fun φ => Complex.exp (Complex.I * (evaluation f φ : ℂ))) μ ∧
    (∫ φ, Complex.exp (Complex.I * (evaluation f φ : ℂ)) ∂μ) =
      Complex.exp ((-‖ι.val f‖ ^ 2 / 2 : ℝ) : ℂ)

/-- On the canonical space the noise evaluates each test vector on the sample (Theorem 3.2). -/
def IsCanonicalEvaluation (ι : Inclusion) (W : SpaceTimeNoise HDual) : Prop :=
  ∀ (f : TestSpace) (ω : HDual), W (ι.1 f) ω = evaluation f ω

/-- The canonical white-noise probability on the dual space. -/
abbrev CanonicalMeasure (ι : Inclusion) := {μ : Measure HDual // IsCanonicalLaw ι μ}

/-- The completed σ-field under the canonical law. -/
@[instance_reducible] def completedSigma (μ : Measure HDual) : MeasurableSpace HDual :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace HDual μ))

/-- The completion of the Gaussian measure. -/
def completedMeasure (μ : Measure HDual) : Measure[completedSigma μ] HDual := μ.completion

/-- The deterministic linear path x ↦ mx. -/
def linearDriftPath (m : ℝ) : C(ℝ, ℝ) where
  toFun x := m * x
  continuous_toFun := continuous_const.mul continuous_id

/-- The two halves of B are independent standard Brownian motions. -/
def IsTwoSidedBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) : Prop :=
  IsBrownianReal (fun t ω => B ω (t : ℝ)) P ∧
  IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P ∧
  IndepFun
    (fun ω (t : ℝ≥0) => B ω (t : ℝ))
    (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P

/-- The centered linear Gaussian family W with inner-product covariance. -/
def IsIsonormalProcess {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ) : Prop :=
  (∀ f, Measurable (W f)) ∧ IsGaussianProcess W P ∧
  (∀ f, Integrable (W f) P ∧ ∫ ω, W f ω ∂P = 0) ∧
  (∀ (a b : ℝ) (f g : H), ∀ᵐ ω ∂P,
    W (a • f + b • g) ω = a * W f ω + b * W g ω) ∧
  ∀ f g, Integrable (fun ω => W f ω * W g ω) P ∧
    ∫ ω, W f ω * W g ω ∂P = inner ℝ f g

/-- Two-sided Brownian law with positive variance rate d and drift m. -/
def IsDriftedBrownianMotion
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) (d m : ℝ) : Prop :=
  0 < d ∧ IsTwoSidedBrownianReal
    (fun ω => (Real.sqrt d)⁻¹ • (B ω - linearDriftPath m)) P

/-- A Brownian environment has continuous rows indexed by the integers. -/
abbrev BrownianRows := ℤ → C(ℝ, ℝ)

/-- Recenter the path at a by subtracting its value there. -/
def reanchorPath (a : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun x := w (x + a) - w a
  continuous_toFun :=
    (w.continuous.comp (continuous_id.add continuous_const)).sub
      continuous_const

/-- Equality in law with the stated σ-field on the range, including a.e. measurability.
The measures determine the two source σ-fields, which can be completions. -/
def SameLaw {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    (mγ : MeasurableSpace γ) (f : α → γ) (g : β → γ)
    (P : Measure[mα] α) (Q : Measure[mβ] β) : Prop :=
  @IdentDistrib α β γ mα mβ mγ f g P Q

end

end KPZHorizon.Horizon.Reading
