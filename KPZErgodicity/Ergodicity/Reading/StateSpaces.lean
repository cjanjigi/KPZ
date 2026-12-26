module

public import KPZErgodicity.Ergodicity.Reading.Busemann

/-! # Initial data and state spaces

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ. The physical solution uses β = 1. Natural numbers include zero.
Definitions for §2 and Appendices C–D.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZErgodicity.Reading

/-- `CICM`: positive continuous densities with every Gaussian-weight mass finite. -/
abbrev Profile := ↥cicm

/-- `sec:unique`: CICP represented by the normalized slice f(0) = 1 of CICM. -/
abbrev State := {f : Profile // f.1 0 = 1}

/-- Admissible densities carry the CICM topology. -/
noncomputable scoped instance instTopologicalSpaceProfile : TopologicalSpace Profile :=
  cicmTopology

/-- Borel structure on the normalized positive slice. -/
noncomputable scoped instance instMeasurableSpaceState : MeasurableSpace State := borel State

/-- The two ordered times of a forward evolution. -/
abbrev ForwardTimes := {st : ℝ × ℝ // st.1 ≤ st.2}

/-- `M₊(ℝ)` in `sec:quotient`: positive Borel measures finite on compact sets.
On the real line these measures are Radon; zero is included. -/
abbrev PositiveRadonMeasure := {μ : Measure ℝ // IsFiniteMeasureOnCompacts μ}

/-- `M_{>0}` in `sec:quotient`: the Radon measures whose support is all of `ℝ`. -/
abbrev FullSupportMeasure := {μ : PositiveRadonMeasure // μ.1.support = Set.univ}

/-- `radon` in `sec:quotient`: full-support measures with one cemetery state. -/
abbrev Radon := FullSupportMeasure ⊕ Unit

/-- Positive finite scaling in `sec:quotient`, also used in the zero-class remark. -/
def measureScalingSetoid : Setoid (Measure ℝ) where
  r μ ν := ∃ c : ℝ≥0, 0 < c ∧ μ = c • ν
  iseqv := {
    refl := fun μ => ⟨1, zero_lt_one, (one_smul ℝ≥0 μ).symm⟩
    symm := by
      rintro μ ν ⟨c, hc, h⟩
      refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
      rw [h, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
    trans := by
      rintro μ ν ρ ⟨c, hc, h⟩ ⟨d, hd, h'⟩
      exact ⟨c * d, mul_pos hc hd, by rw [h, h', smul_smul]⟩ }

/-- `ζ ∼ η` on `radon` in `sec:quotient`; the cemetery has a singleton class. -/
def RadonScaling : Radon → Radon → Prop
  | Sum.inl μ, Sum.inl ν => measureScalingSetoid.r μ.1.1 ν.1.1
  | Sum.inr _, Sum.inr _ => True
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr _, Sum.inl _ => False

/-- The scaling equivalence relation on `radon` in `sec:quotient`. -/
def radonScalingSetoid : Setoid Radon where
  r := RadonScaling
  iseqv := {
    refl := by
      intro x
      cases x with
      | inl μ => exact measureScalingSetoid.refl μ.1.1
      | inr _ => trivial
    symm := by
      intro x y h
      cases x <;> cases y
      · exact measureScalingSetoid.symm h
      · cases h
      · cases h
      · trivial
    trans := by
      intro x y z hxy hyz
      cases x <;> cases y <;> cases z
      · exact measureScalingSetoid.trans hxy hyz
      · cases hyz
      · cases hxy
      · cases hxy
      · cases hxy
      · cases hxy
      · cases hyz
      · trivial }

/-- `Radon` in `lem:quotient`: scaling classes of full-support measures and the cemetery. -/
abbrev RadonQuotient := Quotient radonScalingSetoid

/-- An evolution on scaling classes driven by the common noise. -/
abbrev QuotientEvolution (Ω : Type*) :=
  Ω → ForwardTimes → RadonQuotient → RadonQuotient

/-- The projection `p(ζ) = [ζ]` in `lem:quotient`. -/
def quotientProjection : Radon → RadonQuotient := Quotient.mk radonScalingSetoid

/-- The state `∂` adjoined to `M_{>0}` in `sec:quotient`. -/
def cemetery : Radon := Sum.inr ()

/-- Keep locally finite full-support measures and send other measures to the cemetery. -/
noncomputable def radonState (μ : Measure ℝ) : Radon := by
  classical
  exact if h : IsFiniteMeasureOnCompacts μ ∧ μ.support = Set.univ then
    Sum.inl ⟨⟨μ, h.1⟩, h.2⟩ else cemetery

/-- Measure evolution at inverse temperature one with the earlier time specified. -/
noncomputable def sheEvolution (z : NormalizedGreenFunction)
    (t s : ℝ) (hst : s ≤ t) (μ : Measure ℝ) : Measure ℝ :=
  initialMeasureEvolution z 1 μ ⟨(s, t), hst⟩

/-- The induced Radon evolution with absorbing cemetery. -/
noncomputable def radonEvolution (z : NormalizedGreenFunction)
    (st : ForwardTimes) : Radon → Radon
  | Sum.inl μ => radonState (sheEvolution z st.1.2 st.1.1 st.2 μ.1.1)
  | Sum.inr _ => cemetery

/-- `∫ ψ dμ` in `sec:quotient`, paired with its integrability and defining equation.
The compact test and Radon carrier ensure that this is always a finite integral. -/
noncomputable def testIntegral (μ : PositiveRadonMeasure) (ψ : C_c(ℝ, ℝ)) :
    {r : ℝ // Integrable ψ μ.1 ∧ r = ∫ x : ℝ, ψ x ∂μ.1} := by
  letI : IsFiniteMeasureOnCompacts μ.1 := μ.2
  exact ⟨∫ x : ℝ, ψ x ∂μ.1,
    ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport, rfl⟩

/-- The vague topology in `sec:quotient`: the initial topology of all real compact-test
integrals. Each coordinate carries the integrability certificate in `testIntegral`. -/
@[instance_reducible]
noncomputable def vagueTopology : TopologicalSpace PositiveRadonMeasure :=
  ⨅ ψ : C_c(ℝ, ℝ), TopologicalSpace.induced
    (fun μ : PositiveRadonMeasure => (testIntegral μ ψ).1) inferInstance

/-- The vague subspace topology on `M_{>0}` in `lem:subspace`. -/
@[instance_reducible]
noncomputable def fullSupportTopology : TopologicalSpace FullSupportMeasure :=
  TopologicalSpace.induced Subtype.val vagueTopology

/-- The topology on `radon` in `sec:quotient`, with the cemetery isolated. -/
@[instance_reducible]
noncomputable def radonTopology : TopologicalSpace Radon :=
  TopologicalSpace.coinduced Sum.inl fullSupportTopology ⊔
    TopologicalSpace.coinduced Sum.inr (inferInstance : TopologicalSpace Unit)

/-- The quotient topology of `Radon` in `lem:quotient`. -/
@[instance_reducible]
noncomputable def radonQuotientTopology : TopologicalSpace RadonQuotient :=
  TopologicalSpace.coinduced quotientProjection radonTopology

/-- The topology on classes induced by the scaling quotient. -/
noncomputable scoped instance instTopologicalSpaceRadonQuotient :
    TopologicalSpace RadonQuotient := radonQuotientTopology

/-- The Borel field of the projective Radon space. -/
noncomputable scoped instance instMeasurableSpaceRadonQuotient :
    MeasurableSpace RadonQuotient := borel RadonQuotient

/-- `NEind`: the measure represented by a positive admissible density. -/
noncomputable def density (f : Profile) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f.1 x))

/-- The class represented by a continuous normalized density. -/
noncomputable def continuousStateClass (f : State) :
    RadonQuotient :=
  quotientProjection (radonState (density f.1))

/-- `sec:unique`: the representative f/f(0) of a positive density's class. -/
noncomputable def normalize (f : Profile) : State := by
  let g : Profile := ⟨fun x => f.1 x / f.1 0, by
    refine ⟨f.2.1.div_const _, (fun x => div_pos (f.2.2.1 x) (f.2.2.1 0)), ?_⟩
    intro a ha
    simp_rw [div_eq_mul_inv, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (f.2.2.1 _).le)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top (f.2.2.2 a ha) ENNReal.ofReal_lt_top⟩
  exact ⟨g, div_self (f.2.2.1 0).ne'⟩

/-- `sec:prob-space`, `S7`, `S9`, `women`, `thm:She1`: only the standing
probability-space and noise-action assumptions, with the defining Green-field law. -/
structure SHEModel (Ω : Type*) [MeasurableSpace Ω] where
  /-- `sec:prob-space`: the topology on the source sample space. -/
  topology : TopologicalSpace Ω
  /-- `sec:prob-space`: the assumed Polish topology of the source sample space. -/
  polish :
    letI := topology
    PolishSpace Ω
  /-- `sec:prob-space`: Borel events are in the source probability σ-algebra. -/
  borel_le :
    letI := topology
    borel Ω ≤ (inferInstance : MeasurableSpace Ω)
  /-- `sec:prob-space`: the source measure P on the sample space. -/
  probability : Measure Ω
  /-- `sec:prob-space`: P has total mass one. -/
  isProbability : IsProbabilityMeasure probability
  /-- `sec:prob-space`: the source probability space is complete. -/
  complete : probability.IsComplete
  /-- `sec:prob-space`: the source noise W is indexed by Lebesgue L² of the plane. -/
  noise : SpaceTimeNoise Ω
  /-- `sec:prob-space`: the assumed Gaussian white-noise law of W. -/
  whiteNoise : IsWhiteNoise probability noise
  /-- `women`, `thm:She1`: the constructed continuous normalized Green-field data. -/
  green : NormalizedGreenField Ω
  /-- `women`, `thm:She1`: the defining normalized-chaos law of the supplied field. -/
  rnField : IsNormalizedGreenField probability noise green
  /-- `sec:prob-space`, `S9`: temporal automorphisms, as measurable bijections
  with measurable inverses, for every real shift. -/
  noiseShift : ℝ → Ω ≃ᵐ Ω
  /-- `sec:prob-space`, `S9`: time zero acts as the identity. -/
  shift_zero : ∀ ω, noiseShift 0 ω = ω
  /-- `sec:prob-space`, `S9`: time addition agrees with composition. -/
  shift_add : ∀ u v ω, noiseShift (u + v) ω = noiseShift u (noiseShift v ω)
  /-- `sec:prob-space`: each source automorphism is continuous; its inverse
  is the negative-time automorphism. No joint continuity in the shift is assumed. -/
  shiftContinuous :
    letI := topology
    ∀ u, Continuous (noiseShift u)
  /-- `sec:prob-space`, `S9`: every temporal automorphism preserves P. -/
  shiftPreserving : ∀ u, MeasurePreserving (noiseShift u) probability probability
  /-- `S7`, `S9`: W(f) after shift u equals W applied to the L² translation
  f(t-u,x). Tests are compared almost everywhere on the plane; the sample-space
  event may depend on u and the fixed L² test, as in KE3. -/
  noise_covariance : ∀ (u : ℝ) (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
    (g : ℝ × ℝ → ℝ) =ᵐ[volume] shiftFun (-u) 0 (f : ℝ × ℝ → ℝ) →
    (fun ω => noise f (noiseShift u ω)) =ᵐ[probability] noise g

/-- The model of `thm:She1` from the given Z, noise and time translations. -/
noncomputable def AdmissibleRealization.sheModel {Ω : Type*} [MeasurableSpace Ω] (A :
  AdmissibleRealization Ω)
    (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField A.probability A.noise Z) : SHEModel Ω := by
  -- Restrict the action to the time translations.
  letI := A.topology
  let θ (r : ℝ) : Ω ≃ᵐ Ω :=
    ⟨(A.action (.shift r 0)).toEquiv, (A.hypotheses.2.2.2.2.2.1 _ (Subgroup.subset_closure ⟨.shift
      r 0, rfl⟩)).measurable,
      (A.hypotheses.2.2.2.2.2.1 _ (Subgroup.inv_mem _
        (Subgroup.subset_closure ⟨.shift r 0, rfl⟩))).measurable⟩
  refine ⟨A.topology, A.hypotheses.1, A.hypotheses.2.1, A.probability,
    A.hypotheses.2.2.2.1, A.hypotheses.2.2.1, A.noise, A.hypotheses.2.2.2.2.1, Z, hZ,
    θ, ?_, A.shift_add, fun r => (A.action (.shift r 0)).continuous, fun r =>
      A.hypotheses.2.2.2.2.2.1 _ (Subgroup.subset_closure ⟨.shift r 0, rfl⟩), ?_⟩
  -- Injectivity and composition identify the zero translation.
  · intro ω
    change A.action (.shift 0 0) ω = ω
    exact (A.action (.shift 0 0)).injective (by
      simpa only [zero_add] using (A.shift_add 0 0 ω).symm)
  -- Identify the translated test before applying the noise covariance.
  · intro r f g hg
    change (fun ω => A.noise f (A.action (.shift r 0) ω)) =ᵐ[A.probability] A.noise g
    have heq : A.U.1 (.shift (-r) 0) f = g := Lp.ext ((A.U.2 (.shift (-r) 0) f).trans hg.symm)
    filter_upwards [A.hypotheses.2.2.2.2.2.2.1 (.shift r 0) f] with ω hω
    simpa only [inverseSymmetry, neg_zero, heq] using hω

/-- The admissible continuous KPZ height functions. -/
abbrev HeightProfile := ↥ckpz

/-- Heights modulo constants, represented by the slice h(0) = 0. -/
abbrev HeightState := {h : HeightProfile // h.1 0 = 0}

/-- Joint height states modulo a separate additive constant in each coordinate. -/
abbrev HeightTuple (n : ℕ) := Fin n → HeightState

/-- The CKPZ topology on admissible heights. -/
noncomputable scoped instance instTopologicalSpaceHeightProfile : TopologicalSpace HeightProfile :=
  ckpzTopology

/-- The Borel field of CKPZ. -/
noncomputable scoped instance instMeasurableSpaceHeightProfile : MeasurableSpace HeightProfile :=
  borel HeightProfile

/-- `NEind`: literal extended-valued physical solution, with the prescribed initial value. -/
noncomputable def physicalSolution {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (t :
  Set.Ici S)
    (ω : Ω) (f : Profile) (x : ℝ) : ℝ≥0∞ :=
  if h : S < t.1 then superposition (M.green ω) 1 S t.1 x h (density f)
  else ENNReal.ofReal (f.1 x)

/-- `pr:IC:1`, `CICM`: the domain on which a solution profile is positive, finite and admissible.
-/
def IsRegularAt {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (t : Set.Ici S) (ω : Ω)
  (f : Profile) : Prop :=
  (∀ x, 0 < physicalSolution M S t ω f x ∧ physicalSolution M S t ω f x < ∞) ∧
  (fun x => (physicalSolution M S t ω f x).toReal) ∈ cicm

/-- `CICM`, `NEind`: real-valued solution profile, only on its positive finite CICM domain. -/
noncomputable def solutionProfile {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (t :
  Set.Ici S)
    (ω : Ω) (f : Profile) (h : IsRegularAt M S t ω f) : Profile :=
  ⟨fun x => (physicalSolution M S t ω f x).toReal, h.2⟩

/-- `solve-SHE`, `sec:unique`: domain of continuous CICM-valued physical paths;
this predicate guards the literal formula. -/
structure IsRegularPath {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (ω : Ω) (f :
  Profile) : Prop where
  /-- Positive finite solution profiles belong to CICM at every time. -/
  valid : ∀ t, IsRegularAt M S t ω f
  /-- The solution path is continuous in the profile topology. -/
  continuous : Continuous (fun t => solutionProfile M S t ω f (valid t))

/-- `solve-SHE`: the simultaneous domain for all initial times and admissible densities. -/
def IsRegularSample {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (ω : Ω) : Prop :=
  ∀ S f, IsRegularPath M S ω f

/-- `app:extend`: samples on the derived full-measure domain of physical paths. -/
abbrev Sample {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) := {ω : Ω // IsRegularSample M ω}

/-- The real logarithm of a strictly positive continuous density. -/
noncomputable def logDensityProfile (f : Profile) : HeightProfile :=
  logCICM f

/-- The height of a normalized state, pinned at zero. -/
noncomputable def logDensityState (f : State) : HeightState :=
  ⟨logDensityProfile f.1, by change Real.log (f.1.1 0) = 0; rw [f.2, Real.log_one]⟩

/-- `Sst`: literal normalized physical evolution on its derived valid domain. -/
noncomputable def physicalFlow {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S : ℝ) (t :
  Set.Ici S) (ω : Sample M)
    (f : State) : State := normalize (solutionProfile M S t ω.1 f.1 ((ω.2 S f.1).valid t))

/-- The density obtained by exponentiating an admissible continuous height. -/
noncomputable def expHeightProfile (h : HeightProfile) : Profile :=
  expCKPZ h

/-- The pinned exponential representative in the SHE state space. -/
noncomputable def expHeightState (h : HeightState) : State :=
  ⟨expHeightProfile h.1, by change Real.exp (h.1.1 0) = 1; rw [h.2, Real.exp_zero]⟩

/-- `app:extend`: pull back P to the physical-path domain; the full event is used here. -/
noncomputable def sampleProbability {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) : Measure
  (Sample M) :=
  M.probability.comap Subtype.val

/-- Local upper bound for log g in the static profile class. -/
def LocallyBoundedAboveLog (g : ℝ → positiveReal) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, Real.log (g x : ℝ) ≤ M

/-- The strictly negative ray, used for limits in `W1`--`W''` and `G1`--`G2`. -/
abbrev negativeReal := Set.Iio (0 : ℝ)

/-- Approach to negative infinity on the negative ray (`W1`--`W''`, `G1`--`G2`). -/
def negativeInfinity : Filter negativeReal :=
  Filter.comap (fun r : negativeReal => (r : ℝ)) atBot

/-- Approach to positive infinity on the positive ray (`G1`--`G2`). -/
def positiveInfinity : Filter positiveReal :=
  Filter.comap (fun x : positiveReal => (x : ℝ)) atTop

/-- `G1` of `specialW`: the right slope is `λ` and the opposite tail is strictly smaller. -/
def HasRightGrowth (g : ℝ → positiveReal) (lam : ℝ) : Prop :=
  Filter.limsup (fun x : negativeReal =>
    ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal)) negativeInfinity < (lam : EReal) ∧
  Tendsto (fun x : positiveReal => Real.log (g x : ℝ) / (x : ℝ))
    positiveInfinity (𝓝 lam)

/-- `G2` of `specialW`: the left absolute slope is `|λ|` and the right tail is smaller. -/
def HasLeftGrowth (g : ℝ → positiveReal) (lam : ℝ) : Prop :=
  Tendsto (fun x : negativeReal => Real.log (g x : ℝ) / |(x : ℝ)|)
    negativeInfinity (𝓝 |lam|) ∧
  Filter.limsup (fun x : positiveReal =>
    ((Real.log (g x : ℝ) / (x : ℝ) : ℝ) : EReal)) positiveInfinity < ((|lam| : ℝ) : EReal)

/-- `G3` of `specialW`: the two-sided extended upper slope is nonpositive. -/
def HasZeroGrowth (g : ℝ → positiveReal) : Prop :=
  Filter.limsup (fun x : {x : ℝ // x ≠ 0} =>
    ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal))
    (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |(x : ℝ)|) atTop) ≤ 0

/-- Static profiles at slope λ in `specialW`, with the approved initial-data convention.
In `infBusIC` the initial height f = log g has f(x)/x → λ as |x| → ∞. The extension only
requires a local upper bound on f and the corresponding tail tests G1–G3. -/
def staticInitialDataClass (lam : ℝ) : Set (ℝ → positiveReal) :=
  {g | Measurable g ∧ LocallyBoundedAboveLog g ∧
    (0 < lam → HasRightGrowth g lam) ∧
    (lam < 0 → HasLeftGrowth g lam) ∧
    (lam = 0 → HasZeroGrowth g)}

/-- The time-independent data `f(r,x) = g(x)` in `specialW`. -/
def stationaryDatum (g : ℝ → positiveReal) : InitialDatum := fun _ x => g x

/-- The eventual local-integrability condition on `𝔽_λ` in `def:initF`, added
by the local integrability correction KE12 (Q7). Each sufficiently negative-time slice
is locally integrable on the whole real line. -/
def EventuallyLocallyIntegrable (f : InitialDatum) : Prop :=
  ∀ᶠ r : negativeReal in negativeInfinity,
    LocallyIntegrable (fun x => (f ⟨r, r.property.le⟩ x : ℝ)) volume

/-- `W1` of `def:initF`: the normalized cone infimum has nonnegative lower limit.
The infimum and lower limit take values in the extended reals. -/
def HasConeLowerBound (f : InitialDatum) (lam δ₀ : ℝ) : Prop :=
  0 ≤ Filter.liminf (fun r : negativeReal =>
    ((|(r : ℝ)|⁻¹ : ℝ) : EReal) *
      ⨅ (x : ℝ) (_ : |x / (r : ℝ) + lam| ≤ δ₀),
        ((Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x : ℝ) : EReal))
    negativeInfinity

/-- `W2` of `def:initF`: the same-sign exterior has nonpositive upper limit. -/
def HasRightTailBound (f : InitialDatum) (lam δ : ℝ) : Prop :=
  Filter.limsup (fun r : negativeReal =>
    ⨆ (x : ℝ) (_ : 0 ≤ lam * x) (_ : δ ≤ |x / (r : ℝ) + lam|),
      (((Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x) /
        (|(r : ℝ)| + |x|) : ℝ) : EReal)) negativeInfinity ≤ 0

/-- `W3` of `def:initF`: the opposite-sign half-line, with its single slope witness `μ`. -/
def HasLeftTailBound (f : InitialDatum) (lam μ : ℝ) : Prop :=
  Filter.limsup (fun r : negativeReal =>
    ⨆ (x : ℝ) (_ : lam * x ≤ 0),
      (((Real.log (f ⟨r, r.property.le⟩ x : ℝ) - μ * x) /
        (|(r : ℝ)| + |x|) : ℝ) : EReal)) negativeInfinity ≤ 0

/-- The exterior condition of `W''` in `def:initF` at slope zero. -/
def HasOuterBound (f : InitialDatum) (δ : ℝ) : Prop :=
  Filter.limsup (fun r : negativeReal =>
    ⨆ (x : ℝ) (_ : δ * |(r : ℝ)| ≤ |x|),
      ((Real.log (f ⟨r, r.property.le⟩ x : ℝ) /
        (|(r : ℝ)| + |x|) : ℝ) : EReal)) negativeInfinity ≤ 0

/-- The core condition of `W''` in `def:initF`.
Correction KE12 (Q1) requires core integrability and finiteness
at all sufficiently negative times, with the same radius `c`. The normalized
lower limit retains the extended integral and logarithm. -/
def HasCentralBound (f : InitialDatum) (c : ℝ) : Prop :=
  (∀ᶠ r : negativeReal in negativeInfinity,
    IntegrableOn (fun x => (f ⟨r, r.property.le⟩ x : ℝ)) (Icc (-c) c) volume ∧
      (∫⁻ x in Icc (-c) c, ENNReal.ofReal (f ⟨r, r.property.le⟩ x : ℝ)) < ⊤) ∧
  0 ≤ Filter.liminf (fun r : negativeReal =>
    ((|(r : ℝ)|⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in Icc (-c) c,
        ENNReal.ofReal (f ⟨r, r.property.le⟩ x : ℝ))) negativeInfinity

/-- The initial-data class `𝔽_λ` of `def:initF`, with the Q1 and Q7
corrections (KE12 in ERRATA-AND-DEVIATIONS.md). Slices are Borel at every nonpositive time and
  locally
integrable at all sufficiently negative times, at every slope. Together with
the tail bounds, this gives positive finite Green superpositions at those times.
For nonzero slope, one cone width
works in `W1` and all the `W2` tests, and one witness works in `W3`. At zero,
one exterior width and one core radius work in `W''`. -/
def initialDataClass (lam : ℝ) : Set InitialDatum :=
  {f | (∀ r : nonpositiveTime, Measurable (f r)) ∧
    EventuallyLocallyIntegrable f ∧
    (lam ≠ 0 →
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < |lam| ∧ HasConeLowerBound f lam δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → HasRightTailBound f lam δ) ∧
      ∃ μ : ℝ, -1 < μ / lam ∧ HasLeftTailBound f lam μ) ∧
    (lam = 0 → ∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → HasOuterBound f δ ∧ HasCentralBound f c)}

/-- `subsec:ergodic`, `SHE-kernel`: preservation of every evolved marginal. -/
def IsInvariantInitial {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) : Prop
  :=
  ∀ t : ℝ, ∀ ht : 0 ≤ t, Measure.map
    (fun z : Sample M × State => physicalFlow M 0 ⟨t, ht⟩ z.1 z.2) ((sampleProbability M).prod P)
      = P

/-- `subsec:ergodic`: the forward state-path distribution under independent initialization. -/
noncomputable def forwardStateLaw {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure
  State) :
    Measure (Set.Ici (0 : ℝ) → State) := Measure.map
  (fun z : Sample M × State => fun t => physicalFlow M 0 t z.1 z.2) ((sampleProbability M).prod P)

/-- `subsec:ergodic`: the two-sided state-path shift with product σ-algebra. -/
def stateShift (u : ℝ) (x : ℝ → State) : ℝ → State := fun t => x (t + u)

/-- The cemetery class in the quotient under positive scaling. -/
def cemeteryClass : RadonQuotient :=
  quotientProjection cemetery

/-- The classes that have continuous positive representatives. -/
def continuousClasses : Set RadonQuotient := Set.range continuousStateClass

/-- Borel structure on admissible continuous densities. -/
noncomputable scoped instance instMeasurableSpaceProfile : MeasurableSpace Profile := borel Profile

/-- `subsec:ergodic`: state-path group ergodicity, with one null set per fixed shift. -/
def IsStateShiftErgodic (Q : Measure (ℝ → State)) : Prop :=
  ∀ A : Set (ℝ → State), MeasurableSet A →
    (∀ u : ℝ, ∀ᵐ x ∂Q, (stateShift u x ∈ A ↔ x ∈ A)) → Q A = 0 ∨ Q A = 1

/-- `subsec:ergodic`: ergodicity of the stationary Markov state-path law. -/
def IsErgodicInitial {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) : Prop :=
  IsInvariantInitial M P ∧ ∃ Q : Measure (ℝ → State), IsProbabilityMeasure Q ∧
    (∀ u : ℝ, Measure.map (stateShift u) Q = Q) ∧
    Measure.map (fun x : ℝ → State => fun t : Set.Ici (0 : ℝ) => x t) Q = forwardStateLaw M P ∧
    IsStateShiftErgodic Q

/-- Subtract the value at zero to pin a height class. -/
noncomputable def normalizeHeight (h : HeightProfile) : HeightState :=
  logDensityState (normalize (expHeightProfile h))

/-- Local boundedness of `log g`, the regularity premise of `specialW`. -/
def LocallyBoundedLog (g : ℝ → positiveReal) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, |Real.log (g x : ℝ)| ≤ M

end KPZErgodicity.Reading

end

end
