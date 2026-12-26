module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Polish

/-! # White noise and the Green’s function

T. Alberts, C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*The Green’s function of the parabolic Anderson model and the continuum directed polymer*
(arXiv:2208.11255v3). Here ℕ includes zero, (s,y) starts a path, (t,x) ends it, and β is real.

| Source | Lean |
| --- | --- |
| sec:setting and S7 | IsWhiteNoise, noiseFiltration, IsNoiseCompatible |
| eq:SHEchaos, eq:rnchaos | IsNormalizedGreenField, Environment |
| eq:Greens | IsMildSolution |
| eq:p2pdef | PathLaw |
| prop:rncont | spatialExponent, temporalExponent |
| KPZ sec:WNsetting, realization of S7 | IsCanonicalLaw |

The normalized field is the continuous ratio Z̃. The unnormalized kernel is ρ times Z̃ for
positive durations. L² identities are almost sure for each choice of indices. The noise
comparisons and the KPZ realization follow FINAL-HEADLINE-CDRP §1 (canonical noise).
The Hermite construction implements CDRP S7 via KPZ `sec:WNsetting`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GreensCDRP.GreensFunction.Reading

/-! ## Noise and the chaos expansion -/

/-- §2. Real square-integrable tests on the time-space plane. -/
noncomputable abbrev planeL2 := Lp ℝ 2 (volume : Measure (ℝ × ℝ))

/-- §2. A process indexed by space-time L², abbreviated to display W’s type. -/
abbrev SpaceTimeNoise (Ω : Type*) := planeL2 → Ω → ℝ

/-- sec:setting. Centred Gaussian white noise W, linear almost surely per test pair. -/
def IsWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) : Prop :=
  (∀ f : planeL2, Measurable (W f)) ∧
  IsGaussianProcess W P ∧
  (∀ f : planeL2, Integrable (W f) P ∧ ∫ ω, W f ω ∂P = 0) ∧
  (∀ (a b : ℝ) (f g : planeL2),
    ∀ᵐ ω ∂P, W (a • f + b • g) ω = a * W f ω + b * W g ω) ∧
  ∀ f g : planeL2,
    Integrable (fun ω => W f ω * W g ω) P ∧ ∫ ω, W f ω * W g ω ∂P = inner ℝ f g

/-- eq:SHEchaos. The positive orders of the series converge to V in L²(P). -/
def HasChaosSeriesSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β : ℝ) (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ) (V : Lp ℝ 2 P) : Prop :=
  ∃ g : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
    (∀ k : ℕ, 1 ≤ k → (g k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] f k) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) atTop (𝓝 V)

/-- §1. The heat kernel ρ with the zero extension to nonpositive durations. -/
noncomputable def heatKernel (t x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) *
    indicator (Ioi 0) (fun _ => 1) t

/-- eq:SHEchaos. Continuous linear Wiener integral fixed on disjoint rectangles. -/
def IsMultipleWienerIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (A : Fin k → Set (ℝ × ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (hAf : ∀ i, volume (A i) ≠ ∞) (hAp : volume (univ.pi A) ≠ ∞),
    Pairwise (Function.onFun Disjoint A) →
    (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω

/-- thm:rnreg. Endpoint tuples (s,y,t,x) including the diagonal. -/
def timeOrderedQuadruples : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.1 ≤ p.2.2.1}

/-- thm:rnreg. Continuous candidate for the normalized kernel, with C for continuous maps. -/
abbrev GreenRatio := C(↥timeOrderedQuadruples × ℝ, ℝ)

/-- eq:rnchaos. The ratio of the Green’s function to ρ, extended to s = t. -/
def normalizedGreen (z : GreenRatio) (β s y t x : ℝ) (h : s ≤ t) : ℝ :=
  z (⟨(s, y, t, x), h⟩, β)

/-- eq:SHEchaos. The Green’s function Z at strictly ordered times. -/
noncomputable def greenFunction (z : GreenRatio) (β s y t x : ℝ) (h : s < t) : ℝ :=
  heatKernel (t - s) (x - y) * normalizedGreen z β s y t x h.le

/-- thm:rnreg (iv). The normalized kernel is positive simultaneously at all endpoints. -/
abbrev PositiveField := {z : GreenRatio // ∀ (s y t x β : ℝ) (h : s ≤ t),
  0 < normalizedGreen z β s y t x h}

/-- thm:rnreg. A random field, written as a function of the noise outcome. -/
abbrev GreenField (Ω : Type*) := Ω → GreenRatio

/-- eq:SHEchaos. Product of consecutive heat kernels through k intermediate points. -/
noncomputable def chaosKernel (k : ℕ) (s y t x : ℝ) (p : Fin k → ℝ × ℝ) : ℝ :=
  let q : Fin (k + 2) → ℝ × ℝ := Fin.cons (s, y) (Fin.snoc p (t, x))
  ∏ i : Fin (k + 1),
    heatKernel ((q i.succ).1 - (q (Fin.castSucc i)).1) ((q i.succ).2 - (q (Fin.castSucc i)).2)

/-- eq:rnchaos. Continuous field with the normalized chaos expansion at each point. -/
def IsNormalizedGreenField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) (Z : Ω → GreenRatio) :
    Prop :=
  Measurable Z ∧
  ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
    (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
    ∀ (s y t x β : ℝ) (h : s ≤ t),
      (s < t → ∃ V : Lp ℝ 2 P,
        HasChaosSeriesSum P I β (fun k q => chaosKernel k s y t x q / heatKernel (t - s) (x - y))
          V
          ∧
        (fun ω => normalizedGreen (Z ω) β s y t x h) =ᵐ[P] fun ω => 1 + V ω) ∧
      (s = t → ∀ᵐ ω ∂P, normalizedGreen (Z ω) β s y t x h = 1) ∧
      (β = 0 → ∀ᵐ ω ∂P, normalizedGreen (Z ω) β s y t x h = 1)

/-- thm:rnreg (i). Tuples of dyadic rationals. -/
def dyadicPoints (d : ℕ) : Set (Fin d → ℝ) :=
  {r | ∃ k : Fin d → ℤ, ∃ n : Fin d → ℕ, ∀ i, r i = (k i : ℝ) / 2 ^ n i}

/-- §2 and eq:rnchaos. A probability law, its white noise and a continuous Green field.
Only results involving S7 require specific noise transformations. -/
structure Environment (Ω : Type*) [MeasurableSpace Ω] where
  /-- The law of the environment. -/
  P : Measure Ω
  /-- The law has mass one. -/
  [probability : IsProbabilityMeasure P]
  /-- W indexed by space-time tests. -/
  W : SpaceTimeNoise Ω
  /-- W has the white-noise law. -/
  white : IsWhiteNoise P W
  /-- Z denotes the normalized field, jointly continuous in endpoints and β. -/
  Z : GreenField Ω
  /-- The field uses this very W in its expansion. -/
  chaos : IsNormalizedGreenField P W Z

instance {Ω : Type*} [MeasurableSpace Ω] (M : Environment Ω) :
    IsProbabilityMeasure M.P := M.probability

/-! ## The augmented filtration and the Walsh equation -/

/-- sec:setting. The σ-field generated by measurable null events. -/
@[instance_reducible]
def nullSigmaAlgebra {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}

/-- sec:setting. Tests vanishing almost everywhere outside the closed time band. -/
def timeBandL2 (a b : EReal) : Set planeL2 :=
  {f | ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (p.1 : EReal) ∉ Icc a b → f p = 0}

/-- sec:setting. Noise in a time band augmented by all null events. -/
@[instance_reducible]
def noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) (a b : EReal) :
    a < b → MeasurableSpace Ω := fun _ =>
    (⨆ f ∈ timeBandL2 a b, MeasurableSpace.comap (W f) inferInstance) ⊔
      nullSigmaAlgebra P

/-- sec:setting. Intersection over strictly larger bands, including when s = t. -/
@[instance_reducible]
def noiseFiltration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) (s t : ℝ) (hst : s ≤ t) :
    MeasurableSpace Ω :=
  ⨅ (a : EReal) (b : EReal) (has : a < (s : EReal)) (htb : (t : EReal) < b),
    noiseSigma P W a b (has.trans ((EReal.coe_le_coe_iff.2 hst).trans_lt htb))

/-- thm:rnreg (vi). Adapted random multiples of rectangle indicators. -/
def walshElementaryIntegrands {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (q : ℝ≥0∞) :
    Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :=
  {X | ∃ (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ), a < b ∧ MeasurableSet B ∧
    volume B ≠ ∞ ∧ Measurable[G a has] Y ∧ MemLp Y q P ∧
    (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      fun p => Y p.1 * (Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p.2}

/-- thm:rnreg (vi). Closed span of square-integrable elementary integrands. -/
noncomputable def walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) :
    Submodule ℝ (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :=
  (Submodule.span ℝ (walshElementaryIntegrands P s G 2)).topologicalClosure

/-- thm:rnreg (vi). Walsh isometry specified on adapted rectangles. -/
def IsWalshIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (X : walshDomain P s G) (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ)
    (hR : MeasurableSet (Ioc a b ×ˢ B))
    (hRf : (volume : Measure (ℝ × ℝ)) (Ioc a b ×ˢ B) ≠ ∞),
    a < b → Measurable[G a has] Y → MemLp Y 2 P →
    ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      (fun p => Y p.1 * (Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p.2) →
    (J X : Ω → ℝ) =ᵐ[P] fun ω => Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω

/-- thm:rnreg (vi). Jointly measurable, adapted solution with Walsh L² integrands
on s < r < t, as approved in Run 048, deviations.md (A4). -/
def IsMildSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (β : ℝ) (J₀ : ℝ → ℝ → Ω → ℝ)
    (U : ℝ → ℝ → Ω → ℝ) : Prop :=
  Measurable (fun q : Ω × Ioi s × ℝ => U q.2.1 q.2.2 q.1) ∧
  (∀ (t : ℝ) (hst : s < t) (x : ℝ), Measurable[G t hst.le] (U t x)) ∧
  ∃ J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P, IsWalshIntegral P W s G J ∧
    ∀ (t : ℝ), s < t → ∀ x : ℝ, ∃ X : walshDomain P s G,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        (fun p => (Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 *
          heatKernel (t - p.2.1) (x - p.2.2) * U p.2.1 p.2.2 p.1) ∧
      U t x =ᵐ[P] fun ω => J₀ t x ω + β * (J X : Ω → ℝ) ω

/-- S7. Translation of a test by (s,y). -/
def shiftFun (s y : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => f (p.1 + s, p.2 + y)

/-- §2. The filtration contains past noise and is independent of future increments. -/
def IsNoiseCompatible {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) : Prop :=
  (∀ (t : ℝ) (ht : s ≤ t), G t ht ≤ mΩ) ∧
  (∀ (t t' : ℝ) (ht : s ≤ t) (htt' : t ≤ t'), G t ht ≤ G t' (ht.trans htt')) ∧
  (∀ (t : ℝ) (hst : s < t),
    noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst) ≤ G t hst.le) ∧
  (∀ (t : ℝ) (ht : s ≤ t), Indep (G t ht) (noiseSigma P W (t : EReal) ⊤ (EReal.coe_lt_top t)) P)

/-! ## Noise symmetries in S7 and stationarity -/

/-- S7. Reflection of the space coordinate. -/
def spaceReflectionFun (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => f (p.1, -p.2)

/-- S7. Reflection of the time coordinate. -/
def timeReflectionFun (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => f (-p.1, p.2)

/-- S7. Shear with velocity ν about time s. -/
def shearFun (s ν : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => f (p.1, p.2 + ν * (p.1 - s))

/-- S7. L² dilation. Both scale factors are strictly positive. -/
noncomputable def dilationFun (α l : Ioi (0 : ℝ)) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => Real.sqrt (α.1 * l.1) * f (α.1 * p.1, l.1 * p.2)

/-- S7. Sign reversal of the test. -/
def negationFun (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => -f p

/-- cor:stat. Invariance of the whole continuous path law under translations. -/
def IsStationaryPath {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → C(ℝ, ℝ)) : Prop :=
  AEMeasurable X P ∧ ∀ z : ℝ,
    P.map (fun ω => (X ω).comp (ContinuousMap.addRight z)) = P.map X

/-! ## Continuous path space -/

/-- eq:p2pdef. Continuous paths on [s,t] in the uniform topology, written using C. -/
abbrev Path (s t : ℝ) := C(↥(Icc s t), ℝ)

/-- eq:p2pdef. Probability laws with the topology of weak convergence. -/
abbrev PathLaw (s t : ℝ) := ProbabilityMeasure (Path s t)

/-- prop:polyexist (iii). Restriction of a path to the inner interval. -/
def restrictPath {s u v t : ℝ} (hsu : s ≤ u) (hvt : v ≤ t) (X : Path s t) : Path u v :=
  X.comp ⟨fun r => ⟨r.1, hsu.trans r.2.1, r.2.2.trans hvt⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- prop:polyexist (iii). Observations up to u and from v onwards. -/
@[instance_reducible]
def outsidePathSigma {s u v t : ℝ} (hsu : s < u) (huv : u < v) (hvt : v < t) :
    MeasurableSpace (Path s t) :=
  (⨆ r : ↥(Icc s u), (borel ℝ).comap (fun X : Path s t =>
      X ⟨r.1, r.2.1, r.2.2.trans (huv.trans hvt).le⟩)) ⊔
    (⨆ r : ↥(Icc v t), (borel ℝ).comap (fun X : Path s t =>
      X ⟨r.1, (hsu.trans huv).le.trans r.2.1, r.2.2⟩))

/-! ## Canonical realization of the setting

The comparisons use the three Hermite–Sobolev bridges in FINAL-HEADLINE-CDRP §1.
The six actions implement `lem:cov` in the KPZ `sec:WNsetting` construction.
-/

/-- Formal comparison with `sec:setting` (FINAL-HEADLINE-CDRP §1).
White noise as indexed in the canonical construction. -/
noncomputable def IsCanonicalWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) : Prop :=
  (∀ f : planeL2, Measurable (W f)) ∧
  IsGaussianProcess W P ∧
  (∀ f : planeL2, Integrable (W f) P ∧ ∫ ω, W f ω ∂P = 0) ∧
  (∀ (a b : ℝ) (f g : planeL2),
    ∀ᵐ ω ∂P, W (a • f + b • g) ω = a * W f ω + b * W g ω) ∧
  ∀ f g : planeL2,
    Integrable (fun ω => W f ω * W g ω) P ∧ ∫ ω, W f ω * W g ω ∂P = inner ℝ f g

/-- Formal comparison with `sec:setting` (FINAL-HEADLINE-CDRP §1).
Null events of the canonical construction and their complements. -/
@[instance_reducible]
noncomputable def nullSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}

/-- Formal comparison with `sec:setting` (FINAL-HEADLINE-CDRP §1).
All white-noise coordinates together with the null events. -/
@[instance_reducible]
noncomputable def fullNoiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : planeL2 → Ω → ℝ) : MeasurableSpace Ω :=
  (⨆ f : planeL2, MeasurableSpace.comap (W f) (borel ℝ)) ⊔ nullSigma P

/-- KPZ `sec:WNsetting`. Test space in Hermite coordinates. -/
abbrev testSpace := lp (fun _ : ℕ × ℕ => ℝ) 2

/-- KPZ `sec:WNsetting`. The time-space plane. -/
abbrev Plane := ℝ × ℝ

/-- KPZ `sec:WNsetting`. Normalized ground state for the Hermite basis. -/
noncomputable def groundHermite (x : ℝ) : ℝ :=
  (Real.pi ^ (1 / 4 : ℝ))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- KPZ `sec:WNsetting`. The nth one-dimensional Hermite function. -/
noncomputable def hermite (n : ℕ) (x : ℝ) : ℝ :=
  (Real.rpow 2 ((n : ℝ) / 2) * Real.sqrt (n.factorial : ℝ))⁻¹ *
    ((fun f : ℝ → ℝ => fun y => y * f y - deriv f y)^[n]) groundHermite x

/-- KPZ `sec:WNsetting`. Tensor product basis of the plane. -/
noncomputable def planeHermite (i : ℕ × ℕ) (z : Plane) : ℝ := hermite i.1 z.1 * hermite i.2 z.2

/-- KPZ `sec:WNsetting`. Weight of a test coordinate in the inclusion. -/
noncomputable def hermiteWeight (i : ℕ × ℕ) : ℝ := 4 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 2

/-- KPZ `sec:WNsetting`. The inclusion has prescribed weighted Hermite coefficients. -/
noncomputable def IsInclusion (ι : testSpace →L[ℝ] planeL2) : Prop :=
  ∀ (h : testSpace) (i : ℕ × ℕ),
    Integrable (fun z => ι h z * planeHermite i z) volume ∧
    (∫ z, ι h z * planeHermite i z) = h i / hermiteWeight i

/-- KPZ `sec:WNsetting`. Inclusion of the test space into L² with its coefficient formula. -/
abbrev Inclusion := {ι : testSpace →L[ℝ] planeL2 // IsInclusion ι}

/-- KPZ `sec:WNsetting`. The strong dual of the test space, carrying its Borel law. -/
abbrev TestDual := StrongDual ℝ testSpace

/-- KPZ `sec:WNsetting`. Pair a functional with a test vector. -/
noncomputable def evaluation (f : testSpace) (φ : TestDual) : ℝ := φ f

noncomputable instance instMeasurableSpaceHDual : MeasurableSpace TestDual := borel TestDual

instance instBorelSpaceHDual : BorelSpace TestDual := ⟨rfl⟩

/-- KPZ `sec:WNsetting`. Gaussian characteristic functional with variance ‖ι f‖². -/
noncomputable def IsCanonicalLaw (ι : Inclusion) (μ : Measure TestDual) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ f : testSpace,
    Integrable (fun φ => Complex.exp (Complex.I * (evaluation f φ : ℂ))) μ ∧
    (∫ φ, Complex.exp (Complex.I * (evaluation f φ : ℂ)) ∂μ) =
      Complex.exp ((-‖ι.val f‖ ^ 2 / 2 : ℝ) : ℂ)

/-- KPZ `sec:WNsetting`. A Borel probability with this characteristic functional. -/
abbrev CanonicalMeasure (ι : Inclusion) := {μ : Measure TestDual // IsCanonicalLaw ι μ}

/-- S7. The six noise transformations, with positive dilation parameters. -/
inductive Symmetry where
  | shift (s y : ℝ)
  | shear (s a : ℝ)
  | timeReflection
  | spaceReflection
  | dilation (α lam : ℝ) (hα : 0 < α) (hlam : 0 < lam)
  | negation

/-- S7. Parameters for the inverse action. -/
noncomputable def inverseSymmetry : Symmetry → Symmetry
  | .shift s y => .shift (-s) (-y)
  | .shear s a => .shear s (-a)
  | .timeReflection => .timeReflection
  | .spaceReflection => .spaceReflection
  | .dilation α lam hα hlam => .dilation α⁻¹ lam⁻¹ (inv_pos.mpr hα) (inv_pos.mpr hlam)
  | .negation => .negation

/-- S7. Action on representatives of tests. -/
noncomputable def planeAction : Symmetry → (Plane → ℝ) → Plane → ℝ
  | .shift s y, f, (t, x) => f (t + s, x + y)
  | .shear s a, f, (t, x) => f (t, x + a * (t - s))
  | .timeReflection, f, (t, x) => f (-t, x)
  | .spaceReflection, f, (t, x) => f (t, -x)
  | .dilation α lam _ _, f, (t, x) => Real.sqrt (α * lam) * f (α * t, lam * x)
  | .negation, f, z => -f z

/-- S7. Linear isometries realizing the plane action almost everywhere. -/
noncomputable def IsL2Action (U : Symmetry → planeL2 ≃ₗᵢ[ℝ] planeL2) : Prop :=
  ∀ (q : Symmetry) (f : planeL2), (U q f : Plane → ℝ) =ᵐ[volume] planeAction q f

/-- S7. The six isometric actions on L². -/
abbrev L2Actions := {U : Symmetry → planeL2 ≃ₗᵢ[ℝ] planeL2 // IsL2Action U}

/-- KPZ `sec:WNsetting`. Intertwining of the test and L² actions by ι. -/
noncomputable def IsTestAction (ι : Inclusion) (U : L2Actions) (R : Symmetry → testSpace ≃L[ℝ]
  testSpace) : Prop :=
  ∀ (q : Symmetry) (f : testSpace), ι.val (R q f) = U.val q (ι.val f)

/-- KPZ `sec:WNsetting`. Continuous linear equivalences on the Hilbert test space. -/
abbrev TestActions (ι : Inclusion) (U : L2Actions) :=
  {R : Symmetry → testSpace ≃L[ℝ] testSpace // IsTestAction ι U R}

/-- KPZ `sec:WNsetting`. Precomposition on the dual. -/
noncomputable def dualPullback (R : testSpace →L[ℝ] testSpace) : TestDual →L[ℝ] TestDual :=
  (ContinuousLinearMap.compL ℝ testSpace testSpace ℝ).flip R

/-- KPZ `sec:WNsetting`. Dual action by the inverse test transformation. -/
noncomputable def dualSymmetry {ι : Inclusion} {U : L2Actions} (R : TestActions ι U)
    (q : Symmetry) : TestDual →L[ℝ] TestDual :=
  dualPullback (R.val (inverseSymmetry q)).toContinuousLinearMap

/-- KPZ `sec:WNsetting`. Asymptotic independence of translated events. -/
noncomputable def IsStronglyMixing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : Ω → Ω) :
  Prop :=
  IsProbabilityMeasure P ∧ MeasurePreserving G P P ∧
    ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => P (A ∩ (G^[n]) ⁻¹' B)) atTop (𝓝 (P A * P B))

/-- S7. Group generated by the six types of homeomorphisms. -/
noncomputable def symmetryGroup {Ω : Type*} [TopologicalSpace Ω]
    (G : Symmetry → Ω ≃ₜ Ω) : Subgroup (Ω ≃ₜ Ω) := Subgroup.closure (Set.range G)

/-- KPZ `sec:WNsetting`. Mixing of shifts and shears on the noise field. -/
noncomputable def SatisfiesProbabilitySpaceHypotheses {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] (P : Measure Ω) (W : planeL2 → Ω → ℝ) (U : L2Actions)
    (G : Symmetry → Ω ≃ₜ Ω) : Prop :=
  PolishSpace Ω ∧ borel Ω ≤ ‹MeasurableSpace Ω› ∧ P.IsComplete ∧
  IsProbabilityMeasure P ∧ IsCanonicalWhiteNoise P W ∧
  (∀ g ∈ symmetryGroup G, MeasurePreserving g P P) ∧
  (∀ (q : Symmetry) (f : planeL2),
    ∀ᵐ ω ∂P, W f (G q ω) = W (U.val (inverseSymmetry q) f) ω) ∧
  ∃ hFW : fullNoiseSigma P W ≤ ‹MeasurableSpace Ω›,
    (∀ g ∈ symmetryGroup G,
      @MeasurePreserving Ω Ω (fullNoiseSigma P W) (fullNoiseSigma P W)
        g (P.trim hFW) (P.trim hFW)) ∧
    (∀ s y : ℝ, (s, y) ≠ (0, 0) →
      @IsStronglyMixing Ω (fullNoiseSigma P W) (P.trim hFW) (G (.shift s y))) ∧
    (∀ s a : ℝ, a ≠ 0 →
      @IsStronglyMixing Ω (fullNoiseSigma P W) (P.trim hFW) (G (.shear s a)))

/-- From `lem:cov`. The action θ on outcomes induces A on noise tests, separately for every test. -/
def ActsOnNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : SpaceTimeNoise Ω)
    (θ : Ω → Ω) (A : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) : Prop :=
  ∀ f g : planeL2, (g : ℝ × ℝ → ℝ) =ᵐ[volume] A f →
    (fun ω => W f (θ ω)) =ᵐ[P] W g

/-- Formal comparison with `sec:setting` (FINAL-HEADLINE-CDRP §1).
Interpret a property of a probability space on its completion. -/
def OnCompletion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : [MeasurableSpace Ω] → Measure Ω → Prop) : Prop :=
  letI : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))
  F μ.completion

/-- Product realization of `lem:cov`. The extra coordinate does not enter W. -/
def productNoise {Ξ : Type*} (W : planeL2 → TestDual → ℝ) :
    SpaceTimeNoise (TestDual × Ξ) := fun f ω => W f ω.1

/-- Product realization of `lem:cov`. Each transformation fixes the second coordinate. -/
def productAction {Ξ : Type*} (G : Symmetry → TestDual ≃L[ℝ]
  TestDual)
    (q : Symmetry) (ω : TestDual × Ξ) : TestDual × Ξ :=
  (G q ω.1, ω.2)

/-- From `lem:cov` and `prop:cov`. Noise covariance for the six specified transformations. -/
def HasNoiseCovariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : SpaceTimeNoise Ω) (G : Symmetry → Ω → Ω) : Prop :=
  (∀ u z : ℝ, ActsOnNoise P W (G (.shift (-u) (-z))) (shiftFun u z)) ∧
  ActsOnNoise P W (G .timeReflection) timeReflectionFun ∧
  ActsOnNoise P W (G .spaceReflection) spaceReflectionFun ∧
  (∀ r ν : ℝ, ActsOnNoise P W (G (.shear r (-ν))) (shearFun r ν)) ∧
  (∀ (l : ℝ) (hl : 0 < l), ActsOnNoise P W
    (G (inverseSymmetry (.dilation (l ^ 2) l (pow_pos hl 2) hl))) (dilationFun ⟨l ^ 2, pow_pos hl
      2⟩ ⟨l, hl⟩)) ∧
  ActsOnNoise P W (G .negation) negationFun

/-! ## Moments and Hölder seminorms -/

/-- lem:mombd. Absolute powers with infinite penalty for nonpositive negative moments. -/
noncomputable def momentWeight (a z : ℝ) : ℝ≥0∞ :=
  if a = 0 then 1 else if a < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ a

/-- lem:mombd. Supremum of moments at zero spatial endpoints up to H. -/
noncomputable def momentEnvelope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : GreenField Ω) (a : ℝ) (H : Ici (0 : ℝ)) (β : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (hr : r ∈ Icc 0 (H : ℝ)),
    ∫⁻ ω, momentWeight a (normalizedGreen (Z ω) β 0 0 r 0 hr.1) ∂P

/-- prop:rncont (ii). Exponent γ after the loss 4/p in the continuity criterion. -/
def spatialExponent {p γ : ℝ} (hp : 56 < p) (hγ : γ ∈ Ioo 0 (1 / 2 - 4 / p)) :
    Ioc (0 : ℝ) 1 :=
  ⟨γ, hγ.1, by
    have : 0 < 4 / p := div_pos (by norm_num) (by linarith)
    linarith [hγ.2]⟩

/-- prop:rncont (ii). Time exponent with upper limit b before the loss 4/p. -/
def temporalExponent {p α b : ℝ} (hp : 56 < p) (hb : b ≤ 1)
    (hα : α ∈ Ioo 0 (b - 4 / p)) : Ioc (0 : ℝ) 1 :=
  ⟨α, hα.1, by
    have : 0 < 4 / p := div_pos (by norm_num) (by linarith)
    linarith [hα.2]⟩

/-- lem:mombd. Twice the time radius for the moment envelope. -/
def horizon {T : ℝ} (h : 0 ≤ T) : Ici (0 : ℝ) := ⟨2 * T, mul_nonneg zero_le_two h⟩

/-- eq:rnHoldergap. Positive-duration endpoint tuples. -/
def strictTimeOrderedQuadruples : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 < p.2.2.1}

/-- app:top after app-H7, prop:rncont (ii). Hölder quotient in the four endpoint coordinates. -/
noncomputable def endpointHolderSeminorm (α γ : Ioc (0 : ℝ) 1) (Γ : Set (ℝ × ℝ × ℝ × ℝ))
    (f : ↥Γ → ℝ) : ℝ≥0∞ :=
  ⨆ (p : ↥Γ) (q : ↥Γ) (_ : p ≠ q),
    ENNReal.ofReal (|f p - f q| /
      (|p.1.2.2.1 - q.1.2.2.1| ^ (α : ℝ) + |p.1.1 - q.1.1| ^ (α : ℝ) +
        |p.1.2.2.2 - q.1.2.2.2| ^ (γ : ℝ) + |p.1.2.1 - q.1.2.1| ^ (γ : ℝ)))

/-- app-H7. An order below b ≤ 1 is an admissible Hölder exponent. -/
def holderOrder {a b : ℝ} (h : a ∈ Ioo 0 b) (hb : b ≤ 1) : Ioc (0 : ℝ) 1 :=
  ⟨a, h.1, h.2.le.trans hb⟩

end GreensCDRP.GreensFunction.Reading
