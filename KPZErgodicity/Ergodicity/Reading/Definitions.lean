module

public import KPZErgodicity.Ergodicity.Reading.Evolution

/-! # Stationary laws and common-noise tuples

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
Definitions for the invariant-law theorems.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading

/-- Slopes where the signs agree and all exponential profiles belong to the state space. -/
def busemannTupleDomain {n : ℕ} (lam : Fin n → ℝ) : Set SignedCocycle :=
  {b | (∀ i, lam i ∈ regularSlopes b) ∧
    ∀ (t : ℝ) (i : Fin n),
      (fun x => Real.exp (b (lam i) .minus ((t,0),(t,x)))) ∈ cicm ∧
      Real.exp (b (lam i) .minus ((t,0),(t,0))) = 1}

/-- The sample space of the normalized exponential tuple in `thm:inv-n.i`. -/
noncomputable abbrev TupleSample {Ω : Type*} {n : ℕ} (B : Ω → SignedCocycle) (lam : Fin n → ℝ) :=
  {ω : Ω // B ω ∈ busemannTupleDomain lam}

/-- The tuple of normalized densities from one realization of the cocycle. -/
noncomputable def busemannTupleState {n : ℕ} (lam : Fin n → ℝ)
    (b : busemannTupleDomain lam) (t : ℝ) : Fin n → State :=
  fun i => ⟨⟨fun x => Real.exp (b.1 (lam i) .minus ((t,0),(t,x))),
    (b.2.2 t i).1⟩, (b.2.2 t i).2⟩

/-- The normalized exponential tuple in `thm:inv-n.i`, defined on its valid locus. -/
noncomputable def densityTuple {Ω : Type*} {n : ℕ} (B : Ω → SignedCocycle) (lam : Fin n → ℝ)
    (ω : TupleSample B lam) : ℝ → Fin n → State :=
  busemannTupleState lam ⟨B ω.1, ω.2⟩

/-- The restricted sample measure in `thm:inv-n.i` on the measurable tuple locus.
Its probability mass is certified separately. -/
noncomputable def tupleSampleMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (B :
  Ω → SignedCocycle) (lam : Fin n → ℝ) :
    (MeasurableSet {ω | B ω ∈ busemannTupleDomain lam}) →
    Measure (TupleSample B lam) :=
  fun _ =>
    Measure.comap Subtype.val P

/-- The joint pushforward of the restricted measure in `thm:inv-n.i`.
It has probability mass once the tuple locus is certified full. -/
noncomputable def densityPathLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (B : Ω →
  SignedCocycle) (lam : Fin n → ℝ) :
    (Measurable B) →
    (hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam}) →
    Measure (ℝ → Fin n → State) :=
  fun _ hdom =>
    Measure.map (densityTuple B lam) (tupleSampleMeasure P B lam
        hdom)

/-- The solution relation on quotient classes. -/
def IsQuotientEvolution (z : NormalizedGreenFunction)
    (st : ForwardTimes) (q q' : RadonQuotient) : Prop :=
  ∃ f : Radon, quotientProjection f = q ∧
    quotientProjection (radonEvolution z st f) = q'

/-- At each fixed time pair, the flow is jointly measurable in the noise and initial class. -/
def IsMeasurableEvolution {Ω : Type*} [MeasurableSpace Ω] (S : QuotientEvolution Ω) : Prop :=
  ∀ st, Measurable (fun p : Ω × RadonQuotient => S p.1 st p.2)

/-- The measurable evolution of the quotient classes in `Sols-n`. -/
noncomputable abbrev IsSols {Ω : Type*} [MeasurableSpace Ω] (Z : NormalizedGreenField Ω) (S :
  QuotientEvolution Ω) :=
  (∀ ω st q q', IsQuotientEvolution (Z ω) st q q' ↔ S ω st q = q') ∧
  IsMeasurableEvolution S

/-- A tuple of n classes with the product measurable structure. -/
abbrev RadonTuple (n : ℕ) := Fin n → RadonQuotient

/-- Translation by r on two-sided paths. -/
def tupleTimeShift {X : Type*} (r : ℝ) (p : ℝ → X) : ℝ → X := fun t => p (t + r)

/-- Evolve all coordinates with one realization of the quotient flow. -/
def tupleEvolution {Ω : Type*} (S : QuotientEvolution Ω) {n : ℕ}
    (ω : Ω) (st : ForwardTimes) (q : RadonTuple n) : RadonTuple n :=
  fun i => S ω st (q i)

/-- The forward tuple law from an initial vector independent of the noise. -/
noncomputable def tuplePathLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (ν : Measure (RadonTuple n)) (S : QuotientEvolution Ω) :
    IsMeasurableEvolution S → Measure (ℝ≥0 → RadonTuple n) :=
  fun _ => Measure.map (fun p : Ω × RadonTuple n =>
    fun t : ℝ≥0 => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2) (P.prod ν)

/-- Triviality of path events invariant modulo null sets under every shift. -/
def IsTupleShiftErgodic {n : ℕ} (Q : Measure (ℝ → RadonTuple n)) : Prop :=
  ∀ A : Set (ℝ → RadonTuple n), MeasurableSet A →
    (∀ r : ℝ, ∀ᵐ p ∂Q, tupleTimeShift r p ∈ A ↔ p ∈ A) → Q A = 0 ∨ Q A = 1

/-- Existence of an ergodic stationary extension of the quotient evolution. -/
def IsErgodicTupleInitial {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : QuotientEvolution Ω) (hS : IsMeasurableEvolution S) {n : ℕ}
    (ν : Measure (RadonTuple n)) : Prop :=
  ∃ Q : Measure (ℝ → RadonTuple n), IsProbabilityMeasure Q ∧
    (∀ r : ℝ, Measure.map (tupleTimeShift r) Q = Q) ∧
    Measure.map (fun p : ℝ → RadonTuple n => fun t : ℝ≥0 => p t) Q =
      tuplePathLaw P ν S hS ∧ IsTupleShiftErgodic Q

/-- The exponential of a Brownian path with linear drift. -/
noncomputable def initialProfile (B : C(ℝ, ℝ)) (lam : ℝ) : C(ℝ, ℝ) where
  toFun y := Real.exp (B y + lam * y)
  continuous_toFun := (B.continuous.add (continuous_const.mul continuous_id)).rexp

/-- Paths on which the drifted exponential belongs to CICM. -/
def brownianProfileDomain (lam : ℝ) : Set C(ℝ, ℝ) :=
  {b | (fun x => initialProfile b lam x) ∈ cicm}

/-- Law of the normalized drifted exponential on its admissible path set. -/
noncomputable def brownianStateLaw (Q : Measure C(ℝ, ℝ)) (lam : ℝ) :
    Measure State :=
  Measure.map (fun b : brownianProfileDomain lam =>
    normalize ⟨fun x => initialProfile b.1 lam x, b.2⟩)
    (Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q)

/-- The exponential Brownian class distribution at slope λ. -/
noncomputable def brownianClassLaw (Q : Measure C(ℝ, ℝ)) (lam : ℝ) :
    Measure RadonQuotient :=
  Measure.map continuousStateClass (brownianStateLaw Q lam)

/-- The tuple of scaling classes represented by the given continuous densities. -/
noncomputable def continuousTupleClass {n : ℕ} (f : Fin n → State) :
    RadonTuple n := fun i => continuousStateClass (f i)

/-- The joint SHE class law at time t in `thm:inv-n`. -/
noncomputable abbrev densityClassLaw {n : ℕ} (Q : Measure (ℝ → Fin n → State)) (t : ℝ) :
    Measure (RadonTuple n) := Measure.map (fun p => continuousTupleClass (p t)) Q

/-- The height flow on the regular sample set by the Hopf–Cole formula. -/
noncomputable def heightStateEvolution {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (s : ℝ) (t : Set.Ici s)
    (ω : Sample M) (h : HeightState) : HeightState :=
  logDensityState (physicalFlow M s t ω (expHeightState h))

/-- The common-noise height evolution applied coordinate by coordinate. -/
noncomputable def heightTupleEvolution {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {n : ℕ} (s : ℝ) (t : Set.Ici s)
    (ω : Sample M) (h : HeightTuple n) : HeightTuple n :=
  fun i => heightStateEvolution M s t ω (h i)

/-- The forward joint height law from independent noise and tuple data. -/
noncomputable def heightTuplePathLaw {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {n : ℕ} (ν : Measure (HeightTuple n)) :
    Measure (Set.Ici (0 : ℝ) → HeightTuple n) :=
  Measure.map (fun p : Sample M × HeightTuple n =>
    fun t => heightTupleEvolution M 0 t p.1 p.2)
    ((sampleProbability M).prod ν)

/-- All forward time marginals agree with the given joint height law. -/
def IsInvariantHeightTupleInitial {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {n : ℕ} (ν : Measure (HeightTuple n)) : Prop :=
  ∀ t : Set.Ici (0 : ℝ), Measure.map (fun p => p t) (heightTuplePathLaw M ν) = ν

/-- The scaling class of the exponential of a pinned height. -/
noncomputable def heightStateClass (h : HeightState) : RadonQuotient :=
  continuousStateClass (expHeightState h)

/-- Joint stationarity with an ergodic two-sided extension of the height tuple. -/
def IsErgodicHeightTupleInitial {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {n : ℕ} (ν : Measure (HeightTuple n)) : Prop :=
  IsInvariantHeightTupleInitial M ν ∧
  ∃ R : Measure (ℝ → HeightTuple n), IsProbabilityMeasure R ∧
    (∀ r : ℝ, Measure.map (tupleTimeShift r) R = R) ∧
    Measure.map (fun p : ℝ → HeightTuple n => fun t : Set.Ici (0 : ℝ) => p t) R =
      heightTuplePathLaw M ν ∧
    IsTupleShiftErgodic (Measure.map
      (fun p : ℝ → HeightTuple n => fun t i => heightStateClass (p t i)) R)

/-- Brownian heights with drift λ modulo constants. -/
noncomputable def brownianHeightLaw (Q : Measure C(ℝ, ℝ)) (lam : ℝ) :
    Measure HeightState := Measure.map logDensityState (brownianStateLaw Q lam)

/-- The joint height-class law at time t in `thm:KPZinv-n`. -/
noncomputable abbrev heightClassLaw {n : ℕ} (height : Measure (ℝ → HeightTuple n)) (t : ℝ) :
    Measure (HeightTuple n) := Measure.map (fun p => p t) height

/-- The joint path law of height classes in `thm:KPZinv-n.i`. -/
noncomputable abbrev jointHeightPathLaw {n : ℕ} (Q : Measure (ℝ → Fin n → State)) :
    Measure (ℝ → HeightTuple n) := Measure.map (fun p t i => logDensityState (p t i)) Q

/-- Initial measure obtained by exponentiating the Borel height. -/
noncomputable def heightInitialMeasure (f : BorelHeight) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (f.val x)))

/-- The time-diagonal identity and the finite logarithmic SHE value at positive times. -/
noncomputable def IsHeightEvolutionAt (z : NormalizedGreenFunction)
    (t y s : ℝ) (hst : s ≤ t) (f : BorelHeight) (hgt : ℝ) : Prop := by
  classical
  exact if h : s = t then hgt = f.val y else
    Integrable (fun x => sheGreen z 1
      ⟨(s, x, t, y), lt_of_le_of_ne hst h⟩ *
      Real.exp (f.val x)) ∧
    0 < superposition z 1 s t y (lt_of_le_of_ne hst h)
      (heightInitialMeasure f) ∧
    superposition z 1 s t y (lt_of_le_of_ne hst h)
      (heightInitialMeasure f) < ⊤ ∧
    hgt = Real.log (superposition z 1 s t y
      (lt_of_le_of_ne hst h) (heightInitialMeasure f)).toReal

/-- The height profile obtained from one evolution at the given time. -/
def IsHeightEvolution (z : NormalizedGreenFunction)
    (t s : ℝ) (hst : s ≤ t) (f : BorelHeight) (g : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, IsHeightEvolutionAt z t y s hst f (g y)

/-- Path law on scaling classes for the initial distribution and evolution S. -/
noncomputable def quotientPathLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ν : Measure RadonQuotient) (S : QuotientEvolution Ω) :
    IsMeasurableEvolution S → Measure (ℝ≥0 → RadonQuotient) :=
  fun _ => Measure.map (fun p : Ω × RadonQuotient =>
    fun t : ℝ≥0 => S p.1 ⟨(0, t), t.2⟩ p.2) (P.prod ν)

/-- A scalar class law regarded as a one-coordinate coupling. -/
noncomputable def singletonClassLaw (ν : Measure RadonQuotient) :
    Measure (RadonTuple 1) :=
  Measure.map (fun q : RadonQuotient => fun _ : Fin 1 => q) ν

/-- Almost-linear growth rates at both ends for representatives of a positive class. -/
def HasClassLogSlopes (q : RadonQuotient) (am ap : ℝ) : Prop :=
  q ∈ continuousClasses ∧
  ∀ f : Profile,
    continuousStateClass (normalize f) = q →
    Tendsto (fun x : Set.Iio (0 : ℝ) => (x : ℝ)⁻¹ * Real.log (f.1 x))
      (Filter.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) atBot) (𝓝 am) ∧
    Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ)⁻¹ * Real.log (f.1 x))
      (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop) (𝓝 ap)

/-- Translate the measure, fixing the cemetery state. -/
noncomputable def radonSpatialShift (a : ℝ) : Radon → Radon
  | Sum.inl μ => radonState (Measure.map (fun x : ℝ => x - a) μ.1.1)
  | Sum.inr _ => cemetery

/-- The graph of the spatial action on equivalence classes. -/
def IsClassSpatialShift (a : ℝ) (q q' : RadonQuotient) : Prop :=
  ∃ f : Radon, quotientProjection f = q ∧
    quotientProjection (radonSpatialShift a f) = q'

/-- The measurable translations of the quotient in `cor:erg.ii`, specified by their graphs. -/
def IsMeasurableSpatialAction (T : ℝ → RadonQuotient → RadonQuotient) : Prop :=
  (∀ a q q', IsClassSpatialShift a q q' ↔ T a q = q') ∧ ∀ a, Measurable (T a)

/-- The continuous part of the n-fold class space. -/
def continuousTupleClasses (n : ℕ) : Set (RadonTuple n) :=
  {q | ∀ i, q i ∈ continuousClasses}

/-- The forward restriction of the joint SHE class law in `Sols-n`. -/
noncomputable abbrev forwardDensityClassLaw {n : ℕ} (Q : Measure (ℝ → Fin n → State)) :=
  Measure.map (fun p : ℝ → Fin n → State => fun t : ℝ≥0 => continuousTupleClass (p t)) Q

/-- Translation on paths indexed by nonnegative times. -/
def tupleFutureShift {X : Type*} (r : ℝ≥0) (p : ℝ≥0 → X) : ℝ≥0 → X :=
  fun t => p (t + r)

/-- Stationarity and total ergodicity under nonnegative time shifts in `thm:inv-n.i` and
`thm:KPZinv-n.i`. -/
noncomputable abbrev ForwardStationaryTotallyErgodic {X : Type*} [MeasurableSpace X]
    (Q : Measure (ℝ≥0 → X)) :=
  IsProbabilityMeasure Q ∧
  (∀ r : ℝ≥0, MeasurePreserving (tupleFutureShift r) Q Q) ∧
  ∀ r : ℝ≥0, 0 < r → Ergodic (tupleFutureShift r) Q

/-- The joint representative path law in `thm:inv-n.i`. -/
noncomputable abbrev densityProfilePathLaw {n : ℕ} (Q : Measure (ℝ → Fin n → State)) :
    Measure (ℝ → Fin n → Profile) := Measure.map (fun p t i => (p t i).1) Q

/-- Joint stationarity and total ergodicity under real time shifts in `thm:inv-n.i` and
`thm:KPZinv-n.i`. -/
noncomputable abbrev StationaryTotallyErgodic {X : Type*} [MeasurableSpace X] (Q : Measure (ℝ →
  X)) :=
  IsProbabilityMeasure Q ∧
  (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) Q Q) ∧
  ∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) Q

/-- Stationarity of heights tested on their exponential representatives. -/
def IsInvariantHeightInitial {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (ν : Measure HeightState) : Prop :=
  IsInvariantInitial M (Measure.map expHeightState ν)

/-- The height law on the forward path space from time zero. -/
noncomputable def heightPathLaw {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (ν : Measure HeightState) :
    Measure (Set.Ici (0 : ℝ) → HeightState) :=
  Measure.map (fun p : Sample M × HeightState =>
    fun t => heightStateEvolution M 0 t p.1 p.2)
    ((sampleProbability M).prod ν)

/-- Stationarity and ergodicity of the height law after exponentiation. -/
def IsErgodicHeightInitial {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (ν : Measure HeightState) : Prop :=
  IsErgodicInitial M (Measure.map expHeightState ν)

/-- Left and right asymptotic slopes of the pinned height. -/
def HasHeightSlopes (h : HeightState) (am ap : ℝ) : Prop :=
  ∀ f : HeightProfile, normalizeHeight f = h →
    Tendsto (fun x : Set.Iio (0 : ℝ) => (x : ℝ)⁻¹ * f.1 x)
      (Filter.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) atBot) (𝓝 am) ∧
    Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ)⁻¹ * f.1 x)
      (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop) (𝓝 ap)

/-- Invariance of the height law under the spatial translation by a. -/
def IsHeightSpatiallyInvariant (ν : Measure HeightState) (a : ℝ) : Prop :=
  ∃ T : HeightState → HeightState,
    (∀ h h', IsClassSpatialShift a (heightStateClass h) (heightStateClass h') ↔
      T h = h') ∧ MeasurePreserving T ν ν

/-- The forward restriction of the joint KPZ class law in `Solk-n`. -/
noncomputable abbrev forwardHeightClassLaw {n : ℕ} (height : Measure (ℝ → HeightTuple n)) :=
  Measure.map (fun p : ℝ → HeightTuple n => fun t : Set.Ici (0 : ℝ) => p t) height

/-- The CKPZ representatives of `thm:KPZinv-n.i`, normalized at the origin. -/
noncomputable def heightRepresentatives {n : ℕ} (p : ℝ → HeightTuple n) : ℝ → Fin n →
  HeightProfile :=
  fun t i => (p t i).1

end KPZErgodicity.Reading

end

end
