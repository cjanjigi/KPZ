module

public import KPZHorizon.Horizon.Reading.Setting

/-! # Pinned heights, Brownian queues and the horizon law

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
In the paper H is the KPZ horizon. μ is the joint law of the queue outputs.
Inputs and outputs are pinned at zero. The transform D uses the integral over the past.
The slope test uses the positive liminf of KH-E15.
The errata keys refer to campaigns/kpz-horizon/ERRATA.md.

| Source | Lean |
| --- | --- |
| Theorem 1.1 | IsHeightEvolution, IsBrownianSimplexTuple |
| §2.1 | IsIteratedDeparture, IsHorizonMarginal |
| Proposition 2.10 | IsHorizonLaw |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- The Cole–Hopf profile exp(βf). -/
def expProfile (β : PositiveTemperature) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun y := Real.exp (β.1 * f y)
  continuous_toFun := Real.continuous_exp.comp (continuous_const.mul f.continuous)

/-- View a tuple of continuous profiles as one vector-valued continuous profile. -/
def bundleProfiles {ι : Type*} (f : ι → C(ℝ, ℝ)) : C(ℝ, ι → ℝ) :=
  ContinuousMap.piEquiv ℝ (fun _ : ι => ℝ) f

/-- The pinned height space C₀ consists of continuous paths that vanish at the origin. -/
abbrev PinnedPath := {f : C(ℝ, ℝ) // f 0 = 0}

instance pinnedPathCoeFun : CoeFun PinnedPath (fun _ => ℝ → ℝ) :=
  ⟨fun f => f.1⟩

/-- KPZ evolution by the same Green field in every coordinate, pinned at zero. -/
def IsHeightEvolution {k : ℕ} (z : NormalizedGreenFunction)
    (β : PositiveTemperature) (F : Fin k → PinnedPath) (t : ℝ≥0)
    (U : Fin k → PinnedPath) : Prop :=
  (t = 0 ∧ U = F) ∨
    ∃ ht : 0 < (t : ℝ), ∃ A : C(ℝ, Fin k → ℝ),
      IsNormalizedSheBoundary z β t ht
        (bundleProfiles (fun i => expProfile β (F i).1)) A ∧
      (∀ (y : ℝ) (i : Fin k), 0 < A y i) ∧
      ∀ (y : ℝ) (i : Fin k), U i y = Real.log (A y i) / β.1

/-- The negative half-line without the origin. -/
abbrev NegativeReal : Type := ↥(Set.Iio (0 : ℝ))

/-- Approach to −∞ within the negative half-line. -/
def negativeInfinity : Filter NegativeReal :=
  Filter.comap (fun r : NegativeReal => (r : ℝ)) atBot

/-- The positive half-line without the origin. -/
abbrev PositiveReal : Type := ↥(Set.Ioi (0 : ℝ))

/-- Approach to +∞ within the positive half-line. -/
def positiveInfinity : Filter PositiveReal :=
  Filter.comap (fun x : PositiveReal => (x : ℝ)) atTop

/-- The three height growth conditions at drift λ, including the two tails at zero drift. -/
def HasHeightDrift (F : C(ℝ, ℝ)) (lam : ℝ) : Prop :=
  (0 < lam →
    Filter.limsup (fun x : NegativeReal =>
      ((F x / |(x : ℝ)| : ℝ) : EReal))
        negativeInfinity < (lam : EReal) ∧
    Tendsto (fun x : PositiveReal => F x / (x : ℝ))
      positiveInfinity (𝓝 lam)) ∧
  (lam < 0 →
    Tendsto (fun x : NegativeReal => F x / |(x : ℝ)|)
      negativeInfinity (𝓝 |lam|) ∧
    Filter.limsup (fun x : PositiveReal =>
      ((F x / (x : ℝ) : ℝ) : EReal))
        positiveInfinity < ((|lam| : ℝ) : EReal)) ∧
  (lam = 0 →
    Filter.limsup (fun x : {x : ℝ // x ≠ 0} =>
      ((F x / |(x : ℝ)| : ℝ) : EReal))
        (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |(x : ℝ)|) atTop) ≤ 0)

/-- The space of pinned tuples with prescribed asymptotic drifts. -/
abbrev HeightSlopeState {k : ℕ} (lam : Fin k → ℝ) :=
  {F : Fin k → PinnedPath // ∀ i, HasHeightDrift (F i).1 (lam i)}

/-- A common random evolution acting on an entire tuple of initial heights. -/
abbrev KpzHeightEvolution (Ω : Type*) {k : ℕ} (lam : Fin k → ℝ) :=
  Ω → ℝ≥0 → HeightSlopeState lam → HeightSlopeState lam

/-- Stationarity of the pinned heights driven independently of the initial tuple (KH-E1). -/
def IsStationary {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (lam : Fin k → ℝ)
    (S : KpzHeightEvolution Ω lam)
    (ν : Measure (HeightSlopeState lam)) [IsProbabilityMeasure ν] : Prop :=
  ∀ t : ℝ≥0,
    Measurable (fun p : Ω × HeightSlopeState lam => S p.1 t p.2) ∧
    Measure.map (fun p : Ω × HeightSlopeState lam => S p.1 t p.2) (P.prod ν) = ν

/-- The law of the measurable joint trajectory at all nonnegative times (KH-E2). -/
def kpzHeightPathLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (lam : Fin k → ℝ)
    (S : KpzHeightEvolution Ω lam)
    (ν : Measure (HeightSlopeState lam)) [IsProbabilityMeasure ν]
    (hpath : Measurable
      (fun p : Ω × HeightSlopeState lam => fun t : ℝ≥0 => S p.1 t p.2)) :
    ProbabilityMeasure (ℝ≥0 → HeightSlopeState lam) :=
  ⟨Measure.map (fun p : Ω × HeightSlopeState lam => fun t : ℝ≥0 => S p.1 t p.2) (P.prod ν),
    (Measure.isProbabilityMeasure_map_iff hpath.aemeasurable).mpr inferInstance⟩

/-- Time translation by r of the two-sided height trajectory. -/
def tupleTimeShift {X : Type*} (r : ℝ) (p : ℝ → X) : ℝ → X := fun t => p (t + r)

/-- The forward law has a stationary ergodic extension to all times (KH-E2). -/
def IsTimeErgodic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (lam : Fin k → ℝ)
    (S : KpzHeightEvolution Ω lam)
    (ν : Measure (HeightSlopeState lam)) [IsProbabilityMeasure ν] : Prop :=
  ∃ hpath : Measurable
      (fun p : Ω × HeightSlopeState lam => fun t : ℝ≥0 => S p.1 t p.2),
    ∃ Q : Measure (ℝ → HeightSlopeState lam), IsProbabilityMeasure Q ∧
      (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) Q Q) ∧
      MeasurePreserving
        (fun p : ℝ → HeightSlopeState lam => fun t : ℝ≥0 => p t)
        Q (kpzHeightPathLaw P lam S ν hpath) ∧
      ∀ A : Set (ℝ → HeightSlopeState lam), MeasurableSet A →
        (∀ r : ℝ, ∀ᵐ p ∂Q, tupleTimeShift r p ∈ A ↔ p ∈ A) → Q A = 0 ∨ Q A = 1

/-- The first i + 1 input lines, including the line indexed by i. -/
def pathPrefix {n : ℕ} (Y : Fin n → PinnedPath) (i : Fin n) :
    Fin (i.1 + 1) → PinnedPath :=
  fun j => Y ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩

/-- The integration region xₙ < ⋯ < x₁ < y. -/
def orderedSimplex (n : ℕ) (y : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, x i < y) ∧ StrictAnti x}

/-- The exponential of β times the sum of adjacent input differences on the simplex. -/
def driftWeight (β : PositiveTemperature) {n : ℕ}
    (Y : Fin (n + 1) → PinnedPath) (x : Fin n → ℝ) : ℝ :=
  Finset.prod Finset.univ
    (fun i : Fin n => Real.exp (β.1 * (Y i.succ (x i) - Y i.castSucc (x i))))

/-- Finiteness and strict positivity of the simplex integrals at every endpoint. -/
def HasSimplexIntegrals (β : PositiveTemperature) {n : ℕ}
    (Y : Fin (n + 1) → PinnedPath) : Prop :=
  Measurable (driftWeight β Y) ∧ ∀ y : ℝ,
    MeasurableSet (orderedSimplex n y) ∧
      IntegrableOn (driftWeight β Y) (orderedSimplex n y) ∧
      0 < ∫ x in orderedSimplex n y, driftWeight β Y x

/-- Inputs with the conditions needed to normalize the simplex formula. -/
abbrev SimplexInput (β : PositiveTemperature) (n : ℕ) :=
  {Y : Fin (n + 1) → PinnedPath // HasSimplexIntegrals β Y}

/-- The integral over all ordered jumps before y. -/
def simplexIntegral (β : PositiveTemperature) {n : ℕ} (Y : SimplexInput β n)
    (y : ℝ) : ℝ := ∫ x in orderedSimplex n y, driftWeight β Y.1 x

/-- The tuple F is given by the normalized simplex formula of Theorem 1.1. -/
def IsBrownianSimplexTuple (β : PositiveTemperature) {k : ℕ}
    (Y F : Fin k → PinnedPath) : Prop :=
  ∀ i : Fin k,
    (i.1 = 0 → F i = Y i) ∧
    (0 < i.1 → ∃ hI : HasSimplexIntegrals β (pathPrefix Y i), ∀ y : ℝ,
      Real.exp (β.1 * F i y) = Real.exp (β.1 * pathPrefix Y i 0 y) *
        (simplexIntegral β ⟨pathPrefix Y i, hI⟩ y /
          simplexIntegral β ⟨pathPrefix Y i, hI⟩ 0))

/-- The limiting drift of a profile at the left end of the line. -/
def HasLeftSlope (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun x : NegativeReal => f x / (x : ℝ)) negativeInfinity (𝓝 a)

/-- Tuples of pinned inputs with strictly increasing left slopes in A. -/
def independentInputs (n : ℕ) (A : Set ℝ) : Set (Fin n → PinnedPath) :=
  {Y | ∃ a : Fin n → ℝ, (∀ i, a i ∈ A ∧ HasLeftSlope (Y i) (a i)) ∧ StrictMono a}

/-- The input space with arbitrary finite left slopes. -/
def realInputs (n : ℕ) : Set (Fin n → PinnedPath) := independentInputs n Set.univ

/-- The path increment f(y) − f(x). -/
def increment (f : ℝ → ℝ) (x y : ℝ) : ℝ := f y - f x

/-- Strict order of the increments on every nontrivial interval. -/
def HasSmallerIncrements (f g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x < y → increment f x y < increment g x y

/-- Outputs with slopes in A and strictly increasing increments on every interval. -/
def orderedOutputs (n : ℕ) (A : Set ℝ) : Set (Fin n → PinnedPath) :=
  {η | η ∈ independentInputs n A ∧ ∀ i j : Fin n, i.1 + 1 = j.1 → HasSmallerIncrements (η i) (η j)}

/-- The output space with arbitrary finite left slopes. -/
def realOutputs (n : ℕ) : Set (Fin n → PinnedPath) := orderedOutputs n Set.univ

/-- The left slope gap for a queue is strictly positive in the liminf sense (KH-E15). -/
def HasQueueSlopes (B Y : PinnedPath) : Prop :=
  (0 : EReal) < liminf (fun x : NegativeReal =>
    (((Y x - B x) / (x : ℝ) : ℝ) : EReal)) negativeInfinity

/-- The queue kernel compares the increments over the same interval. -/
def queueKernel (β : PositiveTemperature) (B Y : PinnedPath) (y x : ℝ) : ℝ :=
  Real.exp (β.1 * (increment B x y - increment Y x y))

/-- The exponential weight of Y − B at x. -/
def queueWeight (β : PositiveTemperature) (B Y : PinnedPath) (x : ℝ) : ℝ :=
  Real.exp (β.1 * (Y x - B x))

/-- Both past integrals in the queue formulas are finite and strictly positive. -/
def HasQueueIntegrals (β : PositiveTemperature) (B Y : PinnedPath) : Prop :=
  ∀ y : ℝ,
    (IntegrableOn (queueKernel β B Y y) (Set.Iic y) ∧
      0 < ∫ x in Set.Iic y, queueKernel β B Y y x) ∧
    (IntegrableOn (queueWeight β B Y) (Set.Iic y) ∧
      0 < ∫ x in Set.Iic y, queueWeight β B Y x)

/-- A pair of queue inputs with slope and integral conditions. -/
abbrev QueueInput (β : PositiveTemperature) :=
  {p : PinnedPath × PinnedPath // HasQueueSlopes p.1 p.2 ∧ HasQueueIntegrals β p.1 p.2}

/-- The past mass in the definition of the workload Q. -/
def queueIntegral (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  ∫ x in Set.Iic y, queueKernel β p.1.1 p.1.2 y x

/-- The workload Q is the logarithm of the past mass divided by β. -/
def workload (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  β.1⁻¹ * Real.log (queueIntegral β p y)

/-- The departure path D subtracts the initial workload from the current one. -/
def departure (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  p.1.2 y + workload β p y - workload β p 0

/-- The path D is the pinned departure for the given inputs. -/
def IsDeparture (β : PositiveTemperature) (B Y D : PinnedPath) : Prop :=
  ∃ p : QueueInput β, p.1 = (B, Y) ∧ ∀ y : ℝ, D y = departure β p y

/-- The iterated map D applies one departure to the output of the remaining lines. -/
def IsIteratedDeparture (β : PositiveTemperature) :
    (n : ℕ) → (Fin (n + 1) → PinnedPath) → PinnedPath → Prop
  | 0, Y, η => η = Y 0
  | n + 1, Y, η => ∃ Z : PinnedPath,
      IsIteratedDeparture β n (fun i => Y i.succ) Z ∧ IsDeparture β (Y 0) Z η

/-- The queue transform applies the iterated map to each initial block of lines. -/
def IsQueueTransform (β : PositiveTemperature) {n : ℕ}
    (Y η : Fin n → PinnedPath) : Prop :=
  ∀ i : Fin n, IsIteratedDeparture β i.1 (pathPrefix Y i) (η i)

/-- The strictly ordered drift vector λ. -/
abbrev OrderedDrifts (n : ℕ) := {lam : Fin n → ℝ // StrictMono lam}

/-- The product law ν of pinned Brownian motions has drift vector λ and unit variance rate. -/
def IsBrownianInputLaw {n : ℕ} (lam : OrderedDrifts n) (ν : Measure (Fin n → PinnedPath)) : Prop :=
  IsProbabilityMeasure ν ∧
    iIndepFun (fun i (Y : Fin n → PinnedPath) => (Y i).1) ν ∧
    ∀ i : Fin n, IsDriftedBrownianMotion
      (fun Y : Fin n → PinnedPath => (Y i).1) ν 1 (lam.1 i)

/-- The finite law μ is the image of ν under the ordered queue transform. -/
def IsHorizonMarginal (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n)
    (μ : Measure (Fin n → PinnedPath)) : Prop :=
  ∃ ν : Measure (realInputs n), IsBrownianInputLaw lam (Measure.map Subtype.val ν) ∧
    ∃ F : realInputs n → realOutputs n,
      (∀ Y, IsQueueTransform β Y.1 (F Y).1) ∧ Measurable F ∧
        μ = Measure.map (fun Y => (F Y).1) ν

/-- Right-continuous paths with left limits, indexed by all real drifts. -/
abbrev CadlagPath (E : Type*) [TopologicalSpace E] :=
  {f : ℝ → E // IsCadlag f}

instance coordinateMeasurableSpace (E : Type*) [TopologicalSpace E]
    [MeasurableSpace E] : MeasurableSpace (CadlagPath E) :=
  MeasurableSpace.comap (fun F : CadlagPath E => F.1) MeasurableSpace.pi

/-- The horizon H lies in D(ℝ,C(ℝ)), with local uniform convergence in space. -/
abbrev HorizonPath := CadlagPath C(ℝ, ℝ)

/-- Read the chosen drift coordinates together as one continuous spatial path. -/
def profileProjection {ι : Type*} (t : ι → ℝ)
    (F : CadlagPath C(ℝ, ℝ)) : C(ℝ, ι → ℝ) :=
  ContinuousMap.pi (fun i => F.1 (t i))

/-- The horizon law Pᵦ has marginal μ at every finite ordered list of drifts. -/
def IsHorizonLaw (β : PositiveTemperature)
    (P : Measure HorizonPath) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ (n : ℕ) (lam : OrderedDrifts n), ∃ μ : Measure (Fin n → PinnedPath),
      IsHorizonMarginal β lam μ ∧
        P.map (profileProjection lam.1) =
          μ.map (fun Y => bundleProfiles (fun i => (Y i).1))

/-- Read a càdlàg path at t. -/
def profileAt {E : Type*} [TopologicalSpace E] (t : ℝ) (F : CadlagPath E) : E :=
  F.1 t

end

end KPZHorizon.Horizon.Reading
