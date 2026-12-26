module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Brownian invariance of the KPZ equation

Gu–Quastel, *Integration by parts and invariant measure for KPZ* (arXiv:2409.08465v2).
BI labels refer to the repaired argument in campaigns/brownian-invariance/source/BI-SOURCE.md.
Times and drifts are deterministic. Continuous functions carry the compact-open topology
and its Borel σ-algebra unless the slice topology is specified. ℕ includes zero.

| Source | Lean |
| --- | --- |
| BI-2.1 | Setting, IsNormalizedGreenField |
| BI-2.2, BI-2.3 | initialProfile, IsBrownianOutput, SpatialTestFunction |
| BI-7.1, BI-7.2 | pinnedHeight, pinnedProfile, driftReanchor |
| BI-7.3 | CicmSlice, cicmTopology |
| BI-7.4 | initialPastSigma, futureNoise |
| BI-7.5 | IsRestart, timeTranslateNoiseTest |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance.BrownianInvariance.Reading

/-! ## BI-2.1. Brownian input and white noise -/

/-- BI-2.1. W takes a space-time L² test (time first) to a real random variable.
The abbreviation keeps the function type visible for evaluation. -/
abbrev SpaceTimeNoise (Ω : Type*) := Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ

/-- BI-2.1. W is linear almost surely for each fixed combination, centered and jointly Gaussian.
Its covariance is the space-time L² inner product. -/
def IsWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : SpaceTimeNoise Ω) : Prop :=
  (∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Measurable (W f)) ∧
  IsGaussianProcess W P ∧
  (∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Integrable (W f) P ∧ ∫ ω, W f ω ∂P = 0) ∧
  (∀ (a b : ℝ) (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
    ∀ᵐ ω ∂P, W (a • f + b • g) ω = a * W f ω + b * W g ω) ∧
  ∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
    Integrable (fun ω => W f ω * W g ω) P ∧ ∫ ω, W f ω * W g ω ∂P = inner ℝ f g

/-- BI-2.1. B has independent standard Brownian halves run outward from zero. -/
def IsTwoSidedBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) : Prop :=
  IsBrownianReal (fun t ω => B ω (t : ℝ)) P ∧
  IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P ∧
  IndepFun
    (fun ω (t : ℝ≥0) => B ω (t : ℝ))
    (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P

/-- BI-2.1. The initial Brownian path B and the driving white noise W on the same space.
BI refers to the repaired proof in campaigns/brownian-invariance/source/BI-SOURCE.md. -/
structure Setting {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  /-- The driving space-time noise. -/
  W : SpaceTimeNoise Ω
  /-- The continuous initial height at zero drift. -/
  B : Ω → C(ℝ, ℝ)
  /-- W has the white-noise law. -/
  white_noise : IsWhiteNoise P W
  /-- B has the pinned two-sided Brownian law. -/
  brownian : IsTwoSidedBrownianReal B P
  /-- The path is independent of the entire noise vector. -/
  independent : IndepFun B (fun ω h => W h ω) P

/-! ## BI-2.1. Green function of the stochastic heat equation -/

/-- BI-2.1. The Brownian heat kernel pₜ(x) with variance t for t > 0, extended by zero for t ≤ 0. -/
noncomputable def heat (t x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) *
    Set.indicator (Set.Ioi 0) (fun _ => 1) t

/-- BI-2.1. Endpoints (s,y,t,x) for the normalized Green function, including s = t. -/
def timeOrderedQuadruples : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.1 ≤ p.2.2.1}

/-- BI-2.1. A continuous normalized Green function in both endpoints and noise strength β.
The abbreviation gives direct access to continuous evaluation. -/
abbrev NormalizedGreenFunction := C(↥timeOrderedQuadruples × ℝ, ℝ)

/-- BI-2.1. A random normalized Green function, abbreviated for pointwise evaluation. -/
abbrev NormalizedGreenField (Ω : Type*) := Ω → NormalizedGreenFunction

/-- BI-2.1. Evaluate the normalized field at ordered endpoints and β. -/
def normalizedGreen (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s ≤ t) : ℝ :=
  z (⟨(s, y, t, x), h⟩, β)

/-- BI-2.1. Multiply by the heat kernel for positive elapsed time to recover the Green function. -/
noncomputable def greenFunction (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t) : ℝ :=
  heat (t - s) (x - y) * normalizedGreen z β s y t x h.le

/-- BI-2.1. The k-fold Wiener integral agrees on disjoint rectangles with products of W. -/
def IsMultipleWienerIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : SpaceTimeNoise Ω) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (A : Fin k → Set (ℝ × ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (hAf : ∀ i, volume (A i) ≠ ∞) (hAp : volume (Set.univ.pi A) ≠ ∞),
    Pairwise (Function.onFun Disjoint A) →
    (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω

/-- BI-2.1. The positive orders of the Wiener chaos expansion converge in L² to V.
The witnesses represent the kernels as square-integrable functions. -/
def HasChaosSeriesSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β : ℝ) (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ) (V : Lp ℝ 2 P) : Prop :=
  ∃ g : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
    (∀ k : ℕ, 1 ≤ k → (g k : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] f k) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) atTop (𝓝 V)

/-- BI-2.1. The k-point kernel ρₖ multiplies the heat kernels along the ordered chain.
A nonpositive time increment makes the product zero. -/
noncomputable def rhoK (k : ℕ) (s y t x : ℝ) (p : Fin k → ℝ × ℝ) : ℝ :=
  let q : Fin (k + 2) → ℝ × ℝ := Fin.cons (s, y) (Fin.snoc p (t, x))
  ∏ i : Fin (k + 1),
    heat ((q i.succ).1 - (q (Fin.castSucc i)).1) ((q i.succ).2 - (q (Fin.castSucc i)).2)

/-- BI-2.1. Z is the continuous version of one plus the normalized chaos sum driven by W.
Each identity holds almost surely for fixed endpoints and β. At s = t or β = 0 the value is one.
At s < t the denominator is positive. The outputs below use β = 1. -/
def IsNormalizedGreenField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : SpaceTimeNoise Ω) (Z : NormalizedGreenField Ω) : Prop :=
  Measurable Z ∧
  ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
    (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
    ∀ (s y t x β : ℝ) (h : s ≤ t),
      (s < t → ∃ V : Lp ℝ 2 P,
        HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V ∧
        (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V ω) ∧
      (s = t → ∀ᵐ ω ∂P, Z ω (⟨(s, y, t, x), h⟩, β) = 1) ∧
      (β = 0 → ∀ᵐ ω ∂P, Z ω (⟨(s, y, t, x), h⟩, β) = 1)

/-! ## BI-2.2–2.3. Cole–Hopf solution and slope -/

/-- BI-2.2. Strictly positive continuous profiles, so logs and pinning are defined everywhere.
The abbreviation exposes the subtype topology and Borel structure. -/
abbrev PositiveProfile := {u : C(ℝ, ℝ) // ∀ x : ℝ, 0 < u x}

/-- BI-2.2. The input fλ(y) is exp(B(y) + λy). -/
noncomputable def initialProfile (B : C(ℝ, ℝ)) (lam : ℝ) : C(ℝ, ℝ) where
  toFun y := Real.exp (B y + lam * y)
  continuous_toFun := (B.continuous.add (continuous_const.mul continuous_id)).rexp

scoped notation "fλ(" B ", " lam ")" => initialProfile B lam

/-- BI-2.2. V is the positive finite Green superposition from fλ at unit noise strength.
The integral and positivity conditions hold simultaneously at all x. -/
def IsBrownianOutput (z : NormalizedGreenFunction)
    (B : C(ℝ, ℝ)) (lam s t : ℝ) (hst : s < t) (V : ℝ → ℝ) : Prop :=
  (∀ x : ℝ,
    Integrable (fun y => greenFunction z 1 s y t x hst *
      fλ(B, lam) y) (volume : Measure ℝ) ∧
    0 < ∫ y, greenFunction z 1 s y t x hst * fλ(B, lam) y) ∧
  ∀ x : ℝ, V x =
    ∫ y, greenFunction z 1 s y t x hst * fλ(B, lam) y

/-- BI-2.3. Real smooth compactly supported spatial tests. The abbreviation exposes the subtype. -/
abbrev SpatialTestFunction :=
  {f : ℝ → ℝ // ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f}

-- BI-2.3. Y(f,z) pairs the derivative of log z with f. Each use includes integrability.
scoped notation "Y(" f ", " z ")" => -(∫ x : ℝ, deriv (f).1 x * Real.log ((z).1 x))

/-! ## BI-7.1–7.2. Pinning and drift -/

/-- BI-7.1. The height log u pinned by subtracting its value at zero. -/
noncomputable def pinnedHeight (u : PositiveProfile) : C(ℝ, ℝ) where
  toFun x := Real.log (u.1 x) - Real.log (u.1 0)
  continuous_toFun :=
    (u.1.continuous.log (fun x => (u.2 x).ne')).sub continuous_const

/-- BI-7.1. Divide a positive profile by its value at zero. -/
noncomputable def pinnedProfile (u : PositiveProfile) : PositiveProfile :=
  ⟨⟨fun x => u.1 x / u.1 0, u.1.continuous.div_const _⟩,
    fun x => div_pos (u.2 x) (u.2 0)⟩

/-- BI-7.2. Rλ translates by λT, divides by the value there and adds drift in log scale. -/
noncomputable def driftReanchor (lam T : ℝ) (u : PositiveProfile) : C(ℝ, ℝ) where
  toFun x := Real.exp (lam * x) * u.1 (x + lam * T) / u.1 (lam * T)
  continuous_toFun :=
    ((continuous_const.mul continuous_id).rexp.mul
      (u.1.continuous.comp (continuous_id.add continuous_const))).div_const _

scoped notation "Rλ(" lam ", " T ")" => driftReanchor lam T

/-- BI-7.2. U is the positive finite output from fλ divided by its value at zero.
Integrability and strict positivity at every x include the denominator at x = 0. -/
def IsNormalizedOutput (z : NormalizedGreenFunction)
    (B : C(ℝ, ℝ)) (lam s t : ℝ) (hst : s < t) (U : ℝ → ℝ) : Prop :=
  (∀ x : ℝ,
    Integrable (fun y => greenFunction z 1 s y t x hst *
      fλ(B, lam) y) (volume : Measure ℝ) ∧
    0 < ∫ y, greenFunction z 1 s y t x hst * fλ(B, lam) y) ∧
  ∀ x : ℝ, U x =
    (∫ y, greenFunction z 1 s y t x hst * fλ(B, lam) y) /
    (∫ y, greenFunction z 1 s y t 0 hst * fλ(B, lam) y)

/-! ## BI-7.3. The normalized state space -/

/-- BI-7.3. Positive continuous profiles with finite mass under every Gaussian weight. -/
def cicm : Set (ℝ → ℝ) :=
  {f | Continuous f ∧ (∀ x : ℝ, 0 < f x) ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * f x)) < ∞}

/-- BI-7.3. The CICM topology controls f and 1/f locally uniformly and every weighted mass.
For a > 0 the defining finite nonnegative integral in cicm gives integrability of the
continuous density exp(−ax²) f(x). -/
@[instance_reducible]
noncomputable def cicmTopology : TopologicalSpace ↥cicm :=
  TopologicalSpace.induced
    (fun f : ↥cicm => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) inferInstance ⊓
  TopologicalSpace.induced
    (fun f : ↥cicm =>
      (⟨fun x : ℝ => (f.1 x)⁻¹,
        f.2.1.inv₀ (fun x : ℝ => ne_of_gt (f.2.2.1 x))⟩ : C(ℝ, ℝ))) inferInstance ⊓
  ⨅ a : {a : ℝ // 0 < a},
    TopologicalSpace.induced
      (fun f : ↥cicm => ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * f.1 x)
      inferInstance

/-- BI-7.3. The slice 𝒮 consists of profiles in CICM pinned to one at zero. -/
def CicmSlice := {u : ↥cicm // u.1 0 = 1}

/-- BI-7.3. Give 𝒮 the subspace topology. -/
noncomputable instance instTopologicalSpaceCicmSlice : TopologicalSpace CicmSlice :=
  TopologicalSpace.induced (fun u : CicmSlice => u.1) cicmTopology

/-- BI-7.3. Events on 𝒮 are Borel sets for this topology. -/
noncomputable instance instMeasurableSpaceCicmSlice : MeasurableSpace CicmSlice :=
  borel CicmSlice

/-- BI-7.3. The measurable structure on 𝒮 is Borel. -/
instance instBorelSpaceCicmSlice : BorelSpace CicmSlice := ⟨rfl⟩

/-- BI-7.3. View a slice profile as a continuous function with the compact-open topology. -/
def sliceProfile (u : CicmSlice) : C(ℝ, ℝ) :=
  ⟨u.1.1, u.1.2.1⟩

/-! ## BI-7.4–7.5. Noise bands and time translation -/

/-- BI-7.4. L² tests supported almost everywhere in the closed time band [a,b]. -/
def timeBandL2 (a b : EReal) : Set (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :=
  {f | ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (p.1 : EReal) ∉ Set.Icc a b → f p = 0}

/-- BI-7.4. The σ-algebra generated by the ambient measurable null sets. -/
@[instance_reducible]
def nullSigmaAlgebra {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}

/-- BI-7.4. The noise in [a,b] together with ambient null events. -/
@[instance_reducible]
def noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : SpaceTimeNoise Ω) (a b : EReal) :
    MeasurableSpace Ω :=
  (⨆ f ∈ timeBandL2 a b, MeasurableSpace.comap (W f) inferInstance) ⊔
    nullSigmaAlgebra P

/-- BI-7.4. The σ-algebra generated by B, the band [s,t] and ambient null events. -/
@[instance_reducible]
def initialPastSigma {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : SpaceTimeNoise Ω) (B : Ω → C(ℝ, ℝ))
    (s t : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap B inferInstance ⊔
    noiseSigma P W (s : EReal) (t : EReal)

/-- BI-7.4. All noise coordinates from t onward, with the product σ-algebra. -/
def futureNoise {Ω : Type*} (W : SpaceTimeNoise Ω) (t : ℝ) :
    Ω → (↥(timeBandL2 (t : EReal) ⊤) → ℝ) :=
  fun ω h => W h.1 ω

scoped notation "W₊(" W ", " t ")" => futureNoise W t

/-- BI-7.5. A shift by u sends h to the test (r,z) ↦ h(r−u,z). -/
noncomputable def timeTranslateNoiseTest (u : ℝ)
    (h : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
  Lp.compMeasurePreserving (fun p : ℝ × ℝ => p + (-u, 0))
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (-u, 0)) h

/-! ## BI-7.5. Restart from the slice -/

/-- BI-7.5. The unnormalized solution v restarted from u in 𝒮. -/
def IsRestart (z : NormalizedGreenFunction)
    (u : CicmSlice) (s t : ℝ) (hst : s < t) (v : ℝ → ℝ) : Prop :=
  (∀ x : ℝ,
    Integrable (fun y => greenFunction z 1 s y t x hst * u.1.1 y)
      (volume : Measure ℝ) ∧
    0 < ∫ y, greenFunction z 1 s y t x hst * u.1.1 y) ∧
  ∀ x : ℝ, v x =
    ∫ y, greenFunction z 1 s y t x hst * u.1.1 y

/-- BI-7.5. The restarted solution divided by its value at zero. -/
def IsNormalizedRestart (z : NormalizedGreenFunction)
    (u : CicmSlice) (s t : ℝ) (hst : s < t) (v : ℝ → ℝ) : Prop :=
  (∀ x : ℝ,
    Integrable (fun y => greenFunction z 1 s y t x hst * u.1.1 y)
      (volume : Measure ℝ) ∧
    0 < ∫ y, greenFunction z 1 s y t x hst * u.1.1 y) ∧
  ∀ x : ℝ, v x =
    (∫ y, greenFunction z 1 s y t x hst * u.1.1 y) /
    (∫ y, greenFunction z 1 s y t 0 hst * u.1.1 y)

end KPZInvariance.BrownianInvariance.Reading

end
