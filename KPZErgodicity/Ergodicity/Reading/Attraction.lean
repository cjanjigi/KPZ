module

public import KPZErgodicity.Ergodicity.Reading.Definitions

/-! # Cocycles and synchronization

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
Definitions for cor:1f1s and thm:1f1s.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading

/-- The base `(Ω, 𝓕, ℙ, θ)` and slab fields `𝓕⁽ᵂ⁾_{a:b}` of `app:RDS`.
The group acts at each fixed real time; adjacent past and future fields are independent.
Bounded slabs generate the full noise field, and finite past slabs generate the past.
No ergodicity assumption on the ambient field `𝓕` is imposed. -/
structure WhiteNoiseBase {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝔓 : Measure Ω) where
  /-- The driving time shifts. -/
  theta : ℝ → Ω → Ω
  /-- Zero time fixes each sample. -/
  theta_zero : ∀ ω, theta 0 ω = ω
  /-- Composition adds the times. -/
  theta_add : ∀ s t ω, theta (s + t) ω = theta s (theta t ω)
  /-- Each shift preserves the law. -/
  measure_preserving : ∀ t, MeasurePreserving (theta t) 𝔓 𝔓
  /-- The augmented slab fields. -/
  slab : EReal → EReal → MeasurableSpace Ω
  /-- Each slab lies in the ambient field. -/
  slab_le : ∀ a b, slab a b ≤ mΩ
  /-- Augmented slabs contain all ambient measurable null events (`sec:prob-space`). -/
  slab_null : ∀ (a b : EReal) (A : Set Ω), a ≤ b → MeasurableSet A →
    𝔓 A = 0 → MeasurableSet[slab a b] A
  /-- Inclusion of intervals gives inclusion of fields. -/
  slab_mono : ∀ a b c d, a ≤ c → d ≤ b → slab c d ≤ slab a b
  /-- Time shifts translate the endpoints. -/
  slab_shift : ∀ (t : ℝ) a b,
    MeasurableSpace.comap (theta t) (slab a b) = slab (a + t) (b + t)
  /-- Disjoint past and future fields are independent. -/
  independent : ∀ t : ℝ, Indep (slab ⊥ t) (slab t ⊤) 𝔓
  /-- Finite slabs generate the entire field of the noise. -/
  noise_exhaustion : (⨆ n : ℕ, slab (-(n : EReal)) n) = slab ⊥ ⊤
  /-- Finite past slabs exhaust its past. -/
  past_exhaustion : (⨆ n : ℕ, slab (-(n : EReal)) 0) = slab ⊥ 0

/-- `φ(t,ω,x)` of `phi-def` and `app:RDS`: a continuous, measurable white-noise-type
cocycle on `X`. Time is nonnegative. Joint continuity in time and state holds on
one common full-probability event. Each fixed-time evolution is measurable on its
noise slab, and the cocycle identity has one event for all states at each fixed pair of times. -/
structure Cocycle
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω}
    (B : WhiteNoiseBase 𝔓) where
  /-- The physical evolution on X. -/
  phi : ℝ≥0 → Ω → X → X
  /-- At each fixed time the evolution uses only its noise slab. -/
  phi_measurable : ∀ t : ℝ≥0,
    Measurable[(B.slab 0 (t : ℝ)).prod inferInstance]
      (fun z : Ω × X => phi t z.1 z.2)
  /-- Joint time-state continuity on one common full-probability event (`phi-def`). -/
  phi_continuous : ∀ᵐ ω ∂𝔓, Continuous (fun z : ℝ≥0 × X => phi z.1 ω z.2)
  /-- At time zero the evolution is the identity. -/
  phi_zero : ∀ ω x, phi 0 ω x = x
  /-- For fixed times the identity holds for all states on one event. -/
  cocycle : ∀ s t : ℝ≥0, ∀ᵐ ω ∂𝔓, ∀ x,
    phi (s + t) ω x = phi t (B.theta (s : ℝ) ω) (phi s ω x)

/-- The state-space metric and the physical cocycle over the driving base. -/
abbrev DensityCocycle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : WhiteNoiseBase P) :=
  (d : MetricSpace State) ×
    (letI := d
     Cocycle (X := State) B)

/-- The time-t map of the normalized SHE cocycle. -/
def sheCocyclePhi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : WhiteNoiseBase P} (D : DensityCocycle B)
    (t : ℝ≥0) (ω : Ω) (f : State) : State :=
  @Cocycle.phi Ω State _ D.1 _ P B D.2 t ω f

/-- Compatibility with the profile topology, noise, shifts and physical Green evolution. -/
def IsSheCocycle {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : WhiteNoiseBase M.probability)
    (D : DensityCocycle B) : Prop :=
  D.1.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace State) ∧
  (∀ r ω, B.theta r ω = M.noiseShift r ω) ∧
  (∀ (a b : EReal) (hab : a < b),
    B.slab a b = noiseSigma M.probability M.noise a b hab) ∧
  (∀ a b : EReal, ¬ a < b →
    B.slab a b = nullSigma M.probability) ∧
  ∀ᵐ ω ∂M.probability, ∀ (t : ℝ≥0) (ht : 0 < t) (f : State),
    ∃ d : ℝ,
      IsSolutionValue (M.green ω) 1 0 t 0 ht f.1.1 d ∧
      ∀ x : ℝ, ∃ n : ℝ,
        IsSolutionValue (M.green ω) 1 0 t x ht f.1.1 n ∧
        (sheCocyclePhi D t ω f).1.1 x = n / d

/-- The exponential of a signed Busemann increment at time zero. -/
noncomputable def attractorProfile (b : SignedCocycle) (lam : ℝ)
    (sig : BusemannSign) : C(ℝ, ℝ) :=
  ⟨fun x => Real.exp (normalizedBusemannSpatialProfile b lam sig x),
    Real.continuous_exp.comp (normalizedBusemannSpatialProfile b lam sig).continuous⟩

/-- The class [f] in `f-la6` of the admissible exponential profile. -/
noncomputable def IsAttractorClass (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (u : State)
  : Prop :=
  ∃ f : Profile, (∀ x, f.1 x = attractorProfile b lam sig x) ∧
    normalize f = u

/-- `f` is a measurable invariant graph, with a separate a.e. identity for each time (`fi-inv`). -/
def Cocycle.IsInvariantGraph
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} {B : WhiteNoiseBase 𝔓}
    (D : Cocycle (X := X) B)
    (f : Ω → X) : Prop :=
  Measurable f ∧ ∀ t : ℝ≥0, 0 < t →
    ∀ᵐ ω ∂𝔓, D.phi t ω (f ω) = f (B.theta (t : ℝ) ω)

/-- A measurable profile carried to its translate by the cocycle at each positive time. -/
def IsSheInvariantGraph {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : WhiteNoiseBase P} (D : DensityCocycle B)
    (f : Ω → State) : Prop :=
  @Cocycle.IsInvariantGraph Ω State _ D.1 _ P B D.2 f

/-- The growth conditions at slope λ of the deterministic attraction basin. -/
def HasSlopeGrowth (g : ℝ → positiveReal) (lam : ℝ) : Prop :=
  (0 < lam → HasRightGrowth g lam) ∧
  (lam < 0 → HasLeftGrowth g lam) ∧
  (lam = 0 → HasZeroGrowth g)

/-- Each value of a continuous density viewed as a strictly positive real. -/
def positiveProfile (f : Profile) : ℝ → positiveReal :=
  fun x => ⟨f.1 x, f.2.2.1 x⟩

/-- The prescribed tail conditions for every representative of a profile class. -/
def StateHasSlopeGrowth (f : State) (lam : ℝ) : Prop :=
  ∀ g : Profile, normalize g = f →
    HasSlopeGrowth (positiveProfile g) lam

/-- Borel profiles with locally bounded logarithm and the given slope growth. -/
def borelSlopeClass (lam : ℝ) : Set (ℝ → positiveReal) :=
  {g | Measurable g ∧ LocallyBoundedLog g ∧ HasSlopeGrowth g lam}

/-- The normalized positive-time solution from a Borel density, with finite integrals. -/
def IsPositiveTimeBorelSheState (z : NormalizedGreenFunction)
    (t : positiveReal) (g : ℝ → positiveReal)
    (u : State) : Prop :=
  ∃ d : ℝ,
    IsSolutionValue z 1 0 t.1 0 t.2 (fun x => (g x : ℝ)) d ∧
    ∀ x : ℝ, ∃ n : ℝ,
      IsSolutionValue z 1 0 t.1 x t.2 (fun y => (g y : ℝ)) n ∧
      u.1.1 x = n / d

/-- The forward limit in probability `1f1s-weak` for the Borel profile g.
The distance must induce the topology of normalized profiles. -/
noncomputable abbrev HasForwardLimit {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) {N :
  WhiteNoiseBase M.probability}
    (D : DensityCocycle N) :
    (D.1.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace State)) → (ℝ →
      positiveReal) → (Ω → State) → Prop :=
  fun _ g f =>
    ∃ U : positiveReal → Ω → State,
      (∀ t : positiveReal, Measurable (U t) ∧
        ∀ᵐ ω ∂M.probability,
          IsPositiveTimeBorelSheState (M.green ω) t g (U t ω)) ∧
      TendstoInMeasure M.probability
        (fun t ω => @dist State D.1.toPseudoMetricSpace.toDist
          (U t ω) (f (M.noiseShift (t : ℝ) ω)))
        positiveInfinity (fun _ => (0 : ℝ))

/-- Strictly positive sampling times in T. -/
abbrev PositiveSampledTime (T : Set ℝ≥0) := {t : ℝ≥0 // t ∈ T ∧ 0 < t}

/-- The filter of strictly positive sampled times tending to infinity. -/
def positiveSampledInfinity (T : Set ℝ≥0) : Filter (PositiveSampledTime T) :=
  Filter.comap (fun t : PositiveSampledTime T => t.1) atTop

/-- The pullback limit `1f1s-tmp` for the Borel profile g along unbounded T. -/
noncomputable abbrev HasSampledPullbackLimit {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (T :
  Set ℝ≥0) :
    (¬ BddAbove T) → Ω → (ℝ → positiveReal) → State → Prop :=
  fun _ ω g f =>
    ∃ U : PositiveSampledTime T → State,
      (∀ t : PositiveSampledTime T,
        IsPositiveTimeBorelSheState
          (M.green (M.noiseShift (-(t.1 : ℝ)) ω))
          ⟨(t.1 : ℝ), t.2.2⟩ g (U t)) ∧
      Tendsto U (positiveSampledInfinity T) (𝓝 f)

/-- Signed normalized states at every slope. -/
abbrev AttractorFamily := ℝ → BusemannSign → State

/-- Strictly ordered endpoints of a Green observation up to time zero. -/
abbrev PastGreenEndpoint :=
  {q : (ℝ × ℝ) × (ℝ × ℝ) // q.1.1 < q.2.1 ∧ q.2.1 ≤ 0}

/-- The raw σ-algebra of past Green evaluations in `thm:1f1s` on Ω. -/
noncomputable abbrev pastGreenField {Ω : Type*} (Z : NormalizedGreenField Ω) : MeasurableSpace Ω :=
  ⨆ q : PastGreenEndpoint, MeasurableSpace.comap
    (fun ω => sheGreen (Z ω) 1
      ⟨(q.1.1.1,q.1.1.2,q.1.2.1,q.1.2.2), q.2.1⟩) (borel ℝ)

/-- A normalized profile viewed in the compact-open space. -/
def stateContinuousProfile (f : State) : C(ℝ, ℝ) :=
  ⟨f.1.1, f.1.2.1⟩

/-- The field of the coordinate profiles viewed as continuous functions. -/
scoped instance attractorFamilySigma : MeasurableSpace AttractorFamily :=
  ⨆ (lam : ℝ) (sig : BusemannSign), MeasurableSpace.comap
    (fun a : AttractorFamily => stateContinuousProfile (a lam sig)) (borel C(ℝ, ℝ))

/-- Initial densities indexed by the nonnegative pullback duration. -/
abbrev SampledInitialDatum (T : Set ℝ≥0) := T → ℝ → positiveReal

/-- Restrict a past datum to the times −t for t in T. -/
def sampledInitialDatum (T : Set ℝ≥0) (f : InitialDatum) :
    SampledInitialDatum T :=
  fun t => f ⟨-(t.1 : ℝ), neg_nonpos.mpr t.1.property⟩

/-- Restrictions of the initial-data class to the sampling set. -/
def sampledInitialDataClass (lam : ℝ) (T : Set ℝ≥0) : Set (SampledInitialDatum T) :=
  {f | ∃ F : InitialDatum,
    F ∈ initialDataClass lam ∧ sampledInitialDatum T F = f}

/-- The family of input profiles along the past noise orbit. -/
def sampledOrbitDatum {Ω : Type*} (theta : ℝ → Ω → Ω) (T : Set ℝ≥0)
    (f : Ω → Profile) (ω : Ω) : SampledInitialDatum T :=
  fun t x => ⟨(f (theta (-(t.1 : ℝ)) ω)).1 x,
    (f (theta (-(t.1 : ℝ)) ω)).2.2.1 x⟩

/-- Random initial profiles whose past samples meet the global slope conditions. -/
def globalAttractorBasin {Ω : Type*} (theta : ℝ → Ω → Ω)
    (lam : ℝ) (T : Set ℝ≥0) : Set (Ω → State) :=
  {g | ∃ f : Ω → Profile,
    (∀ ω, normalize (f ω) = g ω) ∧
    ∀ ω, sampledOrbitDatum theta T f ω ∈ sampledInitialDataClass lam T}

/-- Profiles attained at a fixed sample by members of the global basin. -/
def samplewiseAttractorBasin {Ω : Type*} (theta : ℝ → Ω → Ω)
    (lam : ℝ) (T : Set ℝ≥0) (ω : Ω) : Set State :=
  {h | ∃ g ∈ globalAttractorBasin theta lam T, g ω = h}

/-- The positive continuous representative of `f-la6` with value one at zero. -/
noncomputable abbrev IsNormalizedSignedProfile (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
  : Prop :=
  (∀ x : ℝ, 0 < attractorProfile b lam sig x) ∧
  Continuous (attractorProfile b lam sig) ∧ attractorProfile b lam sig 0 = 1

/-- The sampled invariance of the signed profile in `thm:1f1s.phi-inv`. -/
noncomputable abbrev IsSampledProfileInvariant {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) {N
  : WhiteNoiseBase M.probability}
    (D : DensityCocycle N) (T : Set ℝ≥0) (ω : Ω) (f : Ω → State) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
    sheCocyclePhi D (t - s) (M.noiseShift (s : ℝ) ω) (f (M.noiseShift (s : ℝ) ω)) =
      f (M.noiseShift (t : ℝ) ω)

/-- The filter of times in T tending to infinity. -/
def sampledPositiveInfinity (T : Set ℝ≥0) : Filter T :=
  Filter.comap (fun t : T => t.1) atTop

/-- The pullback limit `1f1s-cv` along unbounded T for the basin of `def:HHla`. -/
noncomputable abbrev HasBasinPullbackLimit {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) {N :
  WhiteNoiseBase M.probability}
    (D : DensityCocycle N) (T : Set ℝ≥0) :
    (¬ BddAbove T) → Ω → ℝ → State → Prop :=
  fun _ ω lam f =>
    ∀ g ∈ globalAttractorBasin (fun r ω => M.noiseShift r ω) lam T,
      Tendsto (fun t : T => sheCocyclePhi D t.1
        (M.noiseShift (-(t.1 : ℝ)) ω)
        (g (M.noiseShift (-(t.1 : ℝ)) ω)))
        (sampledPositiveInfinity T) (𝓝 f)

/-- Strict separation of f⁻ and f⁺ at exceptional slopes in `thm:1f1s.different`. -/
noncomputable abbrev HasStrictAttractorSeparation (b : SignedCocycle) (lam : ℝ) : Prop :=
  (∀ x : ℝ, 0 < x →
      attractorProfile b lam .minus x < attractorProfile b lam .plus x) ∧
    ∀ x : ℝ, x < 0 →
      attractorProfile b lam .plus x < attractorProfile b lam .minus x

/-- The state agrees everywhere with the signed exponential profile. -/
def IsAttractorState (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (f : State) : Prop :=
  ∀ x : ℝ, f.1.1 x = attractorProfile b lam sig x

end KPZErgodicity.Reading

end

end
