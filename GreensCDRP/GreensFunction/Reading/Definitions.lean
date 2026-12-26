module

public import GreensCDRP.GreensFunction.Reading.Setting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Initial data, polymer laws and growth

T. Alberts, C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*The Green’s function of the parabolic Anderson model and the continuum directed polymer*
(arXiv:2208.11255v3). Here ℕ includes zero, (s,y) starts a path, (t,x) ends it, and β is real.

| Source | Lean |
| --- | --- |
| eq:ICM, eq:CICM, eq:CKPZ | initialMeasures, initialFunctions, heights |
| eq:superpos and prop:IC | superposition, terminalSuperposition, partition |
| eq:p2pdef and eq:m2mdef | IsPointPolymer, IsMeasurePolymer, IsMeasurePolymerLaw |
| thm:polyreg (iii)–(iv) | IsBoundedBorelTest, IsContinuousCompactlySupportedTest |
| eq:totpos | greenDeterminant |
| prop:rncont, cor:growth | momentEnvelope, jointSeminorm |

All lower integrals are nonnegative and may take the value ∞. Gaussian integrability in
the initial classes makes the real tests in their topologies and distances integrable.
The compactly supported tests use local finiteness. All path laws use Borel sets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GreensCDRP.GreensFunction.Reading

/-! ## Initial measures, densities and heights -/

/-- eq:ICM. Nonzero initial measures with finite Gaussian integrals of every positive rate. -/
def initialMeasures : Set (Measure ℝ) :=
  {μ | μ ≠ 0 ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂μ) < ∞}

/-- eq:ICM. The subtype of nonzero admissible measures, to specify its topology. -/
abbrev InitialMeasure := ↥initialMeasures

/-- lem:ICM. The space of measures with zero included, to specify its topology. -/
abbrev InitialMeasureWithZero := ↥(initialMeasures ∪ {0})

/-- Lemma lem:ICM. Vague convergence plus Gaussian tests on ICM with zero adjoined. -/
@[instance_reducible]
noncomputable def measureTopology : TopologicalSpace InitialMeasureWithZero :=
  (⨅ φ : {φ : ℝ → ℝ // Continuous φ ∧ HasCompactSupport φ},
    TopologicalSpace.induced
      (fun ζ : InitialMeasureWithZero => ∫ x : ℝ, φ.1 x ∂ζ.1) inferInstance) ⊓
  ⨅ a : {a : ℝ // 0 < a},
    TopologicalSpace.induced
      (fun ζ : InitialMeasureWithZero => ∫ y : ℝ, Real.exp (-(a.1 * y ^ 2)) ∂ζ.1) inferInstance

/-- eq:CICM. Strictly positive continuous initial densities with all Gaussian tails integrable. -/
def initialFunctions : Set (ℝ → ℝ) :=
  {f | Continuous f ∧ (∀ x : ℝ, 0 < f x) ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * f x)) < ∞}

/-- Appendix, eq:CICMm. Local uniform convergence of f and 1/f plus Gaussian tests. -/
@[instance_reducible]
noncomputable def functionTopology : TopologicalSpace ↥initialFunctions :=
  TopologicalSpace.induced
    (fun f : ↥initialFunctions => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) inferInstance ⊓
  TopologicalSpace.induced
    (fun f : ↥initialFunctions =>
      (⟨fun x : ℝ => (f.1 x)⁻¹,
        f.2.1.inv₀ (fun x : ℝ => ne_of_gt (f.2.2.1 x))⟩ : C(ℝ, ℝ))) inferInstance ⊓
  ⨅ a : {a : ℝ // 0 < a},
    TopologicalSpace.induced
      (fun f : ↥initialFunctions => ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * f.1 x)
      inferInstance

/-- eq:CKPZ. Continuous heights whose exponentials belong to CICM. -/
def heights : Set (ℝ → ℝ) :=
  {f | Continuous f ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * Real.exp (f x))) < ∞}

/-- Before cor:KPZ. The topology transported by exponentiation. -/
@[instance_reducible]
noncomputable def heightTopology : TopologicalSpace ↥heights :=
  TopologicalSpace.induced
    (fun f : ↥heights => (⟨fun x => Real.exp (f.1 x),
      ⟨Real.continuous_exp.comp f.2.1, fun x => Real.exp_pos (f.1 x), f.2.2⟩⟩ : ↥initialFunctions))
    functionTopology

/-- eq:CICM. The subtype of positive densities, to specify its topology. -/
abbrev InitialFunction := ↥initialFunctions

/-- eq:CKPZ. The subtype of log densities, to specify its topology. -/
abbrev Height := ↥heights

/-- Lemma lem:ICM. The nonzero measures carry the subspace topology. -/
@[instance_reducible]
noncomputable def initialTopology : TopologicalSpace InitialMeasure :=
  TopologicalSpace.induced
    (fun μ : InitialMeasure => (⟨μ.1, Or.inl μ.2⟩ : InitialMeasureWithZero)) measureTopology

noncomputable instance : TopologicalSpace ↥initialMeasures := initialTopology
noncomputable instance : TopologicalSpace ↥(initialMeasures ∪ {0}) := measureTopology
noncomputable instance : TopologicalSpace ↥initialFunctions := functionTopology
noncomputable instance : TopologicalSpace ↥heights := heightTopology

/-- eq:Greens. Closed time domain for propagation, abbreviated to display the diagonal. -/
abbrev OrderedTimes := {q : ℝ × ℝ // q.1 ≤ q.2}

/-- thm:jcont (ii). Positive durations, abbreviated for the smoothing maps. -/
abbrev PositiveTimes := {q : ℝ × ℝ // q.1 < q.2}

/-- Appendix, eq:ICMm. Countably many tests dense on every compact window (D10). -/
def IsTestFamily (φ : ℕ → ℝ → ℝ) : Prop :=
  (∀ j : ℕ, Continuous (φ j) ∧ (∀ x : ℝ, 0 ≤ φ j x) ∧ HasCompactSupport (φ j)) ∧
  ∀ k : ℕ, 1 ≤ k → ∀ f : ℝ → ℝ, Continuous f → (∀ x : ℝ, 0 ≤ f x) →
    tsupport f ⊆ Icc (-(k : ℝ)) (k : ℝ) →
    ∀ ε : ℝ, 0 < ε → ∃ j : ℕ,
      tsupport (φ j) ⊆ Icc (-(k : ℝ)) (k : ℝ) ∧ ∀ x : ℝ, |φ j x - f x| < ε

/-- Appendix, eq:ICMm. Vague and Gaussian tests with summable weights (D10). -/
noncomputable def measureDistance (φ : {φ : ℕ → ℝ → ℝ // IsTestFamily φ})
    (ζ η : InitialMeasureWithZero) : ℝ :=
  (∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) *
    min 1 |(∫ x : ℝ, φ.1 j x ∂ζ.1) - (∫ x : ℝ, φ.1 j x ∂η.1)|) +
  ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) *
    min 1 |(∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ.1) -
      (∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂η.1)|

/-- Appendix, eq:CICMm. Distance testing f, its reciprocal and Gaussian integrals. -/
noncomputable def functionDistance (f g : ↥initialFunctions) : ℝ :=
  (∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) *
    min 1 (sSup ((fun x : ℝ => |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x|) ''
      Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)))) +
  ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) *
    min 1 |(∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * f.1 y) -
      (∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * g.1 y)|

/-- eq:ICMM. Endpoint pairs with joint Gaussian control of order p. -/
def admissiblePairs (p : ℝ≥0) : Set (Measure ℝ × Measure ℝ) :=
  {q | q.1 ∈ initialMeasures ∧ q.2 ∈ initialMeasures ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ z : ℝ, ∫⁻ w : ℝ,
      ENNReal.ofReal (Real.exp (-(a * (w - z) ^ 2)) *
        (1 + |w| ^ (p : ℝ) + |z| ^ (p : ℝ))) ∂q.1 ∂q.2) < ∞}

/-- thm:polyreg (ii). Convergence against continuous compactly supported tests. -/
def TendstoVaguely (μs : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  IsLocallyFiniteMeasure μ ∧ (∀ n : ℕ, IsLocallyFiniteMeasure (μs n)) ∧
  ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
    (∀ n : ℕ, Integrable φ (μs n)) ∧ Integrable φ μ ∧
    Tendsto (fun n => ∫ x, φ x ∂μs n) atTop (𝓝 (∫ x, φ x ∂μ))

/-- thm:polyreg (ii). Variation of the difference via restrictions to increasing windows. -/
noncomputable def variation (μ ζ : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ] : Measure ℝ :=
  ⨆ M : ℕ,
    letI : IsFiniteMeasure (μ.restrict (Icc (-(M : ℝ)) M)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    letI : IsFiniteMeasure (ζ.restrict (Icc (-(M : ℝ)) M)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    ((μ.restrict (Icc (-(M : ℝ)) M)).toSignedMeasure -
      (ζ.restrict (Icc (-(M : ℝ)) M)).toSignedMeasure).totalVariation

/-- Appendix, proof of lem:ICM. Gaussian integrability bounds mass on compact windows. -/
instance (μ : ↥initialMeasures) : IsFiniteMeasureOnCompacts μ.val := by
  have h := μ.2.2 1 one_pos
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hK.isBounded
  let c := ENNReal.ofReal (Real.exp (-(|(1 : ℝ)| * R ^ 2)))
  have hc : c ≠ 0 := by simp [c, Real.exp_pos]
  have hf : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(1 * x ^ 2)))) μ.val := by
    fun_prop
  apply lt_of_le_of_lt (measure_mono
    (show K ⊆ {x | c ≤ ENNReal.ofReal (Real.exp (-(1 * x ^ 2)))} from ?_))
    ((meas_ge_le_lintegral_div hf hc ENNReal.ofReal_ne_top).trans_lt (ENNReal.div_lt_top h.ne hc))
  intro x hx
  have hxR : |x| ≤ R := by simpa [Real.dist_eq] using hR hx
  have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have ha := le_abs_self (1 : ℝ)
  have hmul := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have hmul2 := mul_le_mul_of_nonneg_left hx2 (abs_nonneg (1 : ℝ))
  linarith

/-- thm:polyreg (ii). Total variation of the difference for two members of ICM. -/
noncomputable def endpointVariation (μ ζ : ↥initialMeasures) : Measure ℝ :=
  variation μ.val ζ.val

/-- prop:m2mbasic (v). Full variation of the difference of path laws. -/
noncomputable def pathVariation {s t : ℝ} (M N : PathLaw s t) : ℝ≥0∞ :=
  (M.toMeasure.toSignedMeasure - N.toMeasure.toSignedMeasure).totalVariation univ
/-! ## Superposition from either endpoint -/

/-- eq:superpos. Positive-part extension of the kernel to arbitrary continuous ratios.
On PositiveField the heat kernel and ratio are positive, so this is exactly Z in ℝ≥0∞. -/
noncomputable def positivePartKernel (z : GreenRatio) (β s y t x : ℝ) (h : s < t) : ℝ≥0∞ :=
  ENNReal.ofReal (greenFunction z β s y t x h)

/-- eq:superpos. Green’s function integrated against the initial measure. -/
noncomputable def superposition (z : PositiveField) (β s t x : ℝ) (h : s < t)
    (μ : Measure ℝ) : ℝ≥0∞ := ∫⁻ y, positivePartKernel z.val β s y t x h ∂μ

/-- prop:IC. Integrate the Green’s function over the terminal point. -/
noncomputable def terminalSuperposition (z : PositiveField) (β s t y : ℝ) (h : s < t)
    (ζ : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, positivePartKernel z.val β s y t x h ∂ζ

/-- eq:m2mdef. Total partition mass for an endpoint pair, possibly infinite. -/
noncomputable def partition (z : PositiveField) (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, superposition z β s t x h μ ∂ζ

/-- prop:IC (iii). Supremum of the Gaussian rates at which either endpoint integral diverges. -/
noncomputable def explosionThreshold (μ ζ : Measure ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (_ : 0 < a) (_ : (∫⁻ y, ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ∂μ) = ∞ ∨
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂ζ) = ∞), ENNReal.ofReal a

/-- prop:IC (iv). Time pair with positive duration and one space coordinate. -/
def strictTimeOrderedTriples : Set (ℝ × ℝ × ℝ) := {p | p.1 < p.2.1}

/-- prop:IC (iv). Bounded triples with duration at least δ. -/
def timeSpaceTripleGapBox (T K δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ strictTimeOrderedTriples ∧ p.1 ∈ Icc (-T) T ∧
    p.2.1 ∈ Icc (-T) T ∧ p.2.2 ∈ Icc (-K) K ∧ δ ≤ p.2.1 - p.1}

/-- H-56, prop:IC (iv). Hölder seminorm in both times, space and β. -/
noncomputable def solutionSeminorm (α γ η : Ioc (0 : ℝ) 1) (Γ : Set ((ℝ × ℝ × ℝ) × ℝ))
    (f : ↥Γ → ℝ) : ℝ≥0∞ :=
  ⨆ (p : ↥Γ) (q : ↥Γ) (_ : p ≠ q),
    ENNReal.ofReal (|f p - f q| /
      (|q.1.1.2.1 - p.1.1.2.1| ^ (α : ℝ) + |q.1.1.1 - p.1.1.1| ^ (α : ℝ) +
        |q.1.1.2.2 - p.1.1.2.2| ^ (γ : ℝ) + |q.1.2 - p.1.2| ^ (η : ℝ)))

/-- prop:IC (iv). Domain for Hölder continuity away from zero duration. -/
def solutionBox (T K δ B : ℝ) := timeSpaceTripleGapBox T K δ ×ˢ Icc (-B) B

/-- prop:IC (iv). Forward mass at a point in the (s,t,x,β) box. -/
noncomputable def forwardMass (z : PositiveField) (μ : Measure ℝ) {T K δ B : ℝ}
    (p : ↥(solutionBox T K δ B)) : ℝ≥0∞ :=
  superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 μ

/-- prop:IC (iv). Backward mass at a point in the (s,t,y,β) box. -/
noncomputable def backwardMass (z : PositiveField) (ζ : Measure ℝ) {T K δ B : ℝ}
    (p : ↥(solutionBox T K δ B)) : ℝ≥0∞ :=
  terminalSuperposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 ζ

/-- eq:superpos. The raw withDensity construction uses f⁺ for arbitrary real inputs. -/
noncomputable def positivePartMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- eq:superpos. The measure f dx for nonnegative Borel data. -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measurable f → (∀ x, 0 ≤ f x) → Measure ℝ :=
  fun _ _ => positivePartMeasure f

/-- eq:CICM. The measure associated with a positive continuous initial function. -/
noncomputable def initialDensity (f : InitialFunction) : Measure ℝ :=
  densityMeasure f.1 f.2.1.measurable (fun x => (f.2.2.1 x).le)

/-- eq:KPZdef. The exponential initial measure for a log density. -/
noncomputable def exponentialMeasure (f : ℝ → ℝ) (hf : Measurable f) : Measure ℝ :=
  densityMeasure (Real.exp ∘ f) (Real.measurable_exp.comp hf) (fun x => (Real.exp_pos (f x)).le)

/-- thm:jcont (i). Forward measure evolution with the identity on the diagonal. -/
noncomputable def initialMeasureEvolution (z : PositiveField) (β : ℝ)
    (μ : Measure ℝ) (st : {q : ℝ × ℝ // q.1 ≤ q.2}) : Measure ℝ :=
  if h : st.1.1 < st.1.2 then
    volume.withDensity (fun x => superposition z β st.1.1 st.1.2 x h μ)
  else μ

/-- thm:jcont (i). Backward measure evolution with the identity on the diagonal. -/
noncomputable def terminalMeasureEvolution (z : PositiveField) (β : ℝ)
    (ζ : Measure ℝ) (st : {q : ℝ × ℝ // q.1 ≤ q.2}) : Measure ℝ :=
  if h : st.1.1 < st.1.2 then
    volume.withDensity (fun y => terminalSuperposition z β st.1.1 st.1.2 y h ζ)
  else ζ

/-- eq:HOA. Locally bounded measurable heights with slopes at both infinities. -/
def asymptoticSlopeClass (lm lp : ℝ) : Set (ℝ → ℝ) :=
  {f | Measurable f ∧ (∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, |f x| ≤ C) ∧
    Tendsto (fun x => f x / x) atBot (𝓝 lm) ∧
    Tendsto (fun x => f x / x) atTop (𝓝 lp)}

/-- prop:IC (v). Semigroup identity in both directions for locally finite data. -/
def HasSemigroupLaw (field : PositiveField) : Prop :=
  ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ],
    ∀ (s y t x β r : ℝ) (hsr : s < r) (hrt : r < t),
      superposition field β s t x (hsr.trans hrt) μ =
        (∫⁻ z : ℝ, positivePartKernel field.val β r z t x hrt *
            superposition field β s r z hsr μ) ∧
      terminalSuperposition field β s t y (hsr.trans hrt) μ =
        (∫⁻ z : ℝ, terminalSuperposition field β r t z hrt μ *
          positivePartKernel field.val β s y r z hsr)

/-- prop:IC (vi). Uniform approach to continuous data on bounded windows in both directions. -/
def HasFunctionTrace (z : PositiveField) : Prop :=
  (∀ (g : InitialFunction) (s t x β : ℝ) (h : s < t),
    superposition z β s t x h (initialDensity g) < ∞ ∧
    terminalSuperposition z β s t x h (initialDensity g) < ∞) ∧
    ∀ B K T : ℝ, 0 < B → 0 < K → 0 < T → ∀ f : InitialFunction,
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (g : InitialFunction) (s t x β : ℝ) (h : s < t),
        functionDistance f g < δ → s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        t - s < δ → x ∈ Icc (-K) K → β ∈ Icc (-B) B →
        |(terminalSuperposition z β s t x h (initialDensity g)).toReal - f.1 x| < ε ∧
        |(superposition z β s t x h (initialDensity g)).toReal - f.1 x| < ε

/-- prop:IC (vii). Uniform approach to a measure against Gaussian-dominated tests. -/
def HasMeasureTrace (z : PositiveField) : Prop :=
  ∀ T B : ℝ, 0 < T → 0 < B → ∀ μ : InitialMeasure,
    ∀ (f : ℝ → ℝ) (hc : Continuous f),
      ∀ hf : (∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2))),
      let ν := densityMeasure f hc.measurable (by
        obtain ⟨_, _, _, _, hb⟩ := hf
        exact fun x => (hb x).1)
      Integrable f μ.1 ∧
      (∀ (ζ : InitialMeasure) (s t β : ℝ) (h : s < t),
        partition z β s t h ζ.1 ν < ∞ ∧
        partition z β s t h ν ζ.1 < ∞) ∧
      ∀ φ : {φ : ℕ → ℝ → ℝ // IsTestFamily φ},
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (ζ : InitialMeasure) (s t β : ℝ) (h : s < t),
            measureDistance φ ⟨μ.1, Or.inl μ.2⟩ ⟨ζ.1, Or.inl ζ.2⟩ < δ →
            s ∈ Icc (-T) T → t ∈ Icc (-T) T → t - s < δ → β ∈ Icc (-B) B →
            |(partition z β s t h ζ.1 ν).toReal - (∫ y, f y ∂μ.1)| < ε ∧
            |(partition z β s t h ν ζ.1).toReal - (∫ x, f x ∂μ.1)| < ε

/-- thm:jcont (i). Forward and backward evolutions as maps on measures. -/
def IsMeasureFlow (z : PositiveField)
    (F G : (ℝ × InitialMeasure × OrderedTimes) → InitialMeasure) : Prop :=
  (∀ q, (F q).1 = initialMeasureEvolution z q.1 q.2.1.1 q.2.2 ∧
     (G q).1 = terminalMeasureEvolution z q.1 q.2.1.1 q.2.2)

/-- thm:jcont (ii). Forward and backward densities after a positive duration. -/
def IsDensityFlow (z : PositiveField)
    (F G : (ℝ × InitialMeasure × PositiveTimes) → InitialFunction) : Prop :=
  (∀ q, (F q).1 =
       (fun x => (superposition z q.1 q.2.2.1.1 q.2.2.1.2 x
         q.2.2.2 q.2.1.1).toReal) ∧
     (G q).1 =
       (fun y => (terminalSuperposition z q.1 q.2.2.1.1 q.2.2.1.2 y
         q.2.2.2 q.2.1.1).toReal))

/-- thm:jcont (iii). Both maps on initial functions with the identity at equal times. -/
def IsFunctionFlow (z : PositiveField)
    (F G : (ℝ × InitialFunction × OrderedTimes) → InitialFunction) : Prop :=
  (∀ (β : ℝ) (f : InitialFunction) (s t : ℝ) (h : s < t),
    (F (β, f, ⟨(s, t), h.le⟩)).1 =
         (fun x => (superposition z β s t x h (initialDensity f)).toReal) ∧
       (G (β, f, ⟨(s, t), h.le⟩)).1 =
         (fun y => (terminalSuperposition z β s t y h (initialDensity f)).toReal)) ∧
    (∀ (β : ℝ) (f : InitialFunction) (t : ℝ),
    (F (β, f, ⟨(t, t), le_refl t⟩)).1 = f.1 ∧
       (G (β, f, ⟨(t, t), le_refl t⟩)).1 = f.1)

/-- eq:KPZdef. Forward log evolution for a strictly positive finite solution. -/
noncomputable def forwardHeight (z : PositiveField) (β s t : ℝ) (h : s < t)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∀ x, 0 < superposition z β s t x h (exponentialMeasure f hf) ∧
      superposition z β s t x h (exponentialMeasure f hf) < ∞) → ℝ → ℝ :=
  fun _ x => Real.log (superposition z β s t x h (exponentialMeasure f hf)).toReal

/-- eq:KPZdef. Backward log evolution for a strictly positive finite solution. -/
noncomputable def backwardHeight (z : PositiveField) (β s t : ℝ) (h : s < t)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∀ y, 0 < terminalSuperposition z β s t y h (exponentialMeasure f hf) ∧
      terminalSuperposition z β s t y h (exponentialMeasure f hf) < ∞) → ℝ → ℝ :=
  fun _ y => Real.log (terminalSuperposition z β s t y h (exponentialMeasure f hf)).toReal

/-- cor:KPZ. The Hopf–Cole map requires positive finite mass and fixes the diagonal. -/
def IsHeightFlow (z : PositiveField)
    (F : (ℝ × Height × OrderedTimes) → Height) : Prop :=
  (∀ (β : ℝ) (f : Height) (s t : ℝ) (h : s < t), ∃ hmass,
    (F (β, f, ⟨(s, t), h.le⟩)).1 = forwardHeight z β s t h f.1 f.2.1.measurable hmass) ∧
  (∀ (β : ℝ) (f : Height) (s : ℝ), (F (β, f, ⟨(s, s), le_refl s⟩)).1 = f.1)
/-! ## Polymer laws -/

/-- app-H7 and eq:p2phold. Path increments divided by elapsed time to the power η. -/
noncomputable def pathHolderSeminorm (η : Ioc (0 : ℝ) 1) {s t : ℝ} (X : Path s t) : ℝ≥0∞ :=
  ⨆ (u : ↥(Icc s t)) (v : ↥(Icc s t)) (_ : u ≠ v),
    ENNReal.ofReal (|X u - X v| / |u.1 - v.1| ^ (η : ℝ))

/-- eq:p2pdef. Interior density for a bridge, guarded by positivity of the kernels. -/
noncomputable def bridgeMarginal (z : GreenRatio) (β y x : ℝ) {k : ℕ}
    (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) :
    (0 < z (⟨(τ 0, y, τ (Fin.last (k + 1)), x), hτ.monotone (Fin.zero_le _)⟩, β)) →
    (∀ (w : Fin k → ℝ) (i : Fin (k + 1)),
      let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
      0 < z (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, β)) → Measure (Fin k → ℝ) :=
  fun _ _ =>
    (volume : Measure (Fin k → ℝ)).withDensity (fun w =>
      let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
      ENNReal.ofReal ((∏ i : Fin (k + 1),
        heatKernel (τ i.succ - τ i.castSucc) (q i.succ - q i.castSucc) *
          z (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
            (hτ Fin.castSucc_lt_succ).le⟩, β)) /
        (heatKernel (τ (Fin.last (k + 1)) - τ 0) (x - y) *
          z (⟨(τ 0, y, τ (Fin.last (k + 1)), x), hτ.monotone (Fin.zero_le _)⟩, β))))

/-- eq:p2pdef. Point-to-point law determined by every finite interior marginal. -/
def IsPointPolymer : (z : GreenRatio) → (β s y t x : ℝ) → s < t → PathLaw s t → Prop :=
  fun z β s y t x _ Q =>
    ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ),
      (τ 0).1 = s → (τ (Fin.last (k + 1))).1 = t → ∃ hden hstep,
        (Q : Measure (Path s t)).map
          (fun X => fun i : Fin k => X (τ i.succ.castSucc)) =
        bridgeMarginal z β y x (fun i => (τ i).1) (Subtype.strictMono_coe _ |>.comp hτ)
          hden hstep

/-- eq:m2mdef. Measurable endpoint mixture with positive finite normalizer. -/
def IsMeasurePolymer (z : PositiveField) (β s t : ℝ) (h : s < t)
    (μ ζ : Measure ℝ) (Q : ℝ → ℝ → PathLaw s t) (M : PathLaw s t) : Prop :=
  (μ, ζ) ∈ admissiblePairs 4 ∧ (∀ y x : ℝ, IsPointPolymer z.val β s y t x h (Q y x)) ∧
  0 < partition z β s t h μ ζ ∧ partition z β s t h μ ζ < ∞ ∧
  ∀ A : Set (Path s t), MeasurableSet A →
    Measurable (fun p : ℝ × ℝ => (Q p.1 p.2 : Measure (Path s t)) A) ∧
    (M : Measure (Path s t)) A = (partition z β s t h μ ζ)⁻¹ *
      (∫⁻ y : ℝ, ∫⁻ x : ℝ,
        positivePartKernel z.val β s y t x h *
          (Q y x : Measure (Path s t)) A ∂ζ ∂μ)

/-- eq:m2mdef. M is the measure-to-measure polymer law from (s,μ) to (t,ζ) at β. -/
def IsMeasurePolymerLaw (z : PositiveField) (β s t : ℝ) (h : s < t)
    (μ ζ : Measure ℝ) (M : PathLaw s t) : Prop :=
  ∃ Q, IsMeasurePolymer z β s t h μ ζ Q M

/-- eq:m2mpoly. Joint law including endpoints, with positive finite normalizer. -/
noncomputable def mixedMarginal (z : PositiveField) (β s t : ℝ) (h : s < t)
    (μ ζ : Measure ℝ) : (μ, ζ) ∈ admissiblePairs 4 →
    ∀ {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ),
    (τ 0).1 = s → (τ (Fin.last (k + 1))).1 = t →
    (0 < partition z β s t h μ ζ) →
    (partition z β s t h μ ζ < ∞) →
    (∀ y x : ℝ, 0 < normalizedGreen z.val β s y t x h.le) →
    (∀ (q : Fin (k + 2) → ℝ) (i : Fin (k + 1)),
      0 < z.val (⟨((τ i.castSucc).1, q i.castSucc, (τ i.succ).1, q i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, β)) → Measure (Fin (k + 2) → ℝ) :=
  fun _ {k} τ hτ _ _ _ _ _ _ =>
    (Measure.pi (fun i : Fin (k + 2) =>
      Fin.cases μ (fun j : Fin (k + 1) => Fin.lastCases ζ (fun _ : Fin k => volume) j) i
      )).withDensity (fun q => ENNReal.ofReal (∏ i : Fin (k + 1),
        heatKernel ((τ i.succ).1 - (τ i.castSucc).1) (q i.succ - q i.castSucc) *
          z.val (⟨((τ i.castSucc).1, q i.castSucc, (τ i.succ).1, q i.succ),
            (hτ Fin.castSucc_lt_succ).le⟩, β)) /
        partition z β s t h μ ζ)

/-- prop:polyexist (iii), prop:m2mbasic (iv), thm:polyreg (iii). B_b on paths or ℝ. -/
def IsBoundedBorelTest {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

/-- prop:polyexist (iii) and prop:m2mbasic (iv). Conditional expectation given both outer
segments. F is integrable inside each bridge and its restriction is integrable under M. -/
def HasSegmentConditionalLaw {s u v t : ℝ} (hsu : s < u) (huv : u < v) (hvt : v < t)
    (M : PathLaw s t) (Q : ℝ → ℝ → PathLaw u v) : Prop :=
  ∀ F : Path u v → ℝ, IsBoundedBorelTest F →
    let ambient : MeasurableSpace (Path s t) := inferInstance
    let outside := outsidePathSigma hsu huv hvt
    letI : MeasurableSpace (Path s t) := ambient
    let test : Path s t → ℝ := fun X => F (restrictPath hsu.le hvt.le X)
    let predicted : Path s t → ℝ := fun X =>
      ∫ Y, F Y ∂(Q (X ⟨u, hsu.le, (huv.trans hvt).le⟩)
        (X ⟨v, (hsu.trans huv).le, hvt.le⟩)).toMeasure
    outside ≤ ambient ∧ (∀ a b : ℝ, Integrable F (Q a b).toMeasure) ∧
    Integrable test M.toMeasure ∧ Measurable[outside] predicted ∧
    condExp outside M.toMeasure test =ᵐ[M.toMeasure] predicted

/-- thm:polyreg (iv). C_c(ℝ,ℝ) consists of compactly supported continuous functions. -/
def IsContinuousCompactlySupportedTest (f : ℝ → ℝ) : Prop := Continuous f ∧ HasCompactSupport f

/-- thm:polyreg (iii). Parameters (β,s,t,x) with r strictly inside. -/
abbrev Interior (r : ℝ) := {p : ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.1}

/-- thm:polyreg (iv). Parameters (β,s,y) for a fixed terminal time. -/
abbrev ForwardBoundary (r t : ℝ) := {p : ℝ × ℝ × ℝ // p.2.1 ≤ r ∧ p.2.1 < t}

/-- thm:polyreg (iv). Parameters (β,t,x) for a fixed initial time. -/
abbrev BackwardBoundary (s r : ℝ) := {p : ℝ × ℝ × ℝ // r ≤ p.2.1 ∧ s < p.2.1}

/-- thm:polyreg. A test of X at a time inside its closed interval. -/
def observe {s t : ℝ} (f : ℝ → ℝ) (r : ↥(Icc s t)) (X : Path s t) : ℝ := f (X r)
/-! ## Order of endpoints and path laws -/

/-- eq:totpos. Strictly increasing configurations of n points. -/
def weylChamber (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x}

/-- eq:totpos. Determinant with starts indexing rows and ends indexing columns. -/
noncomputable def greenDeterminant (z : GreenRatio) (β s t : ℝ)
    (h : s < t) {n : ℕ} (y x : Fin n → ℝ) : ℝ :=
  Matrix.det (fun i j => greenFunction z β s (y i) t (x j) h)

/-- thm:strpos. Positive determinants for every ordered pair. -/
def IsStrictlyTotallyPositive (z : GreenRatio) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (s t : ℝ) (h : s < t) (β : ℝ) (x y : Fin n → ℝ),
    x ∈ weylChamber n → y ∈ weylChamber n → 0 < greenDeterminant z β s t h y x

/-- Appendix, stochastic order. Test by bounded continuous increasing path functions. -/
def IsStochasticallyDominated {s t : ℝ} (P Q : Measure C(↥(Icc s t), ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
  ∀ F : C(C(↥(Icc s t), ℝ), ℝ), (∃ C : ℝ, ∀ X, |F X| ≤ C) →
    (∀ X Y : C(↥(Icc s t), ℝ), (∀ u, X u ≤ Y u) → F X ≤ F Y) →
    Integrable F P ∧ Integrable F Q ∧ ∫ X, F X ∂P ≤ ∫ X, F X ∂Q

/-- prop:m2mbasic (v). Symmetric difference of the reciprocal partition masses in ℝ≥0∞. -/
noncomputable def inverseDifference (a b : ℝ≥0∞) : ℝ≥0∞ :=
  (a⁻¹ - b⁻¹) + (b⁻¹ - a⁻¹)

/-- prop:m2mbasic (v). Four terms from changing ζ first and then μ (POL-10).
An infinite crossed mass gives the extended upper bound ∞. -/
noncomputable def variationBound (z : PositiveField) (β s t : ℝ) (h : s < t)
    (μ₁ ζ₁ μ₂ ζ₂ : Measure ℝ) (h₁ : (μ₁, ζ₁) ∈ admissiblePairs 4)
    (h₂ : (μ₂, ζ₂) ∈ admissiblePairs 4) : ℝ≥0∞ :=
  let mass := partition z β s t h
  if mass μ₁ ζ₂ = ∞ then ∞ else
    mass μ₁ (endpointVariation ⟨ζ₂, h₂.2.1⟩ ⟨ζ₁, h₁.2.1⟩) / mass μ₁ ζ₁ +
    mass μ₁ ζ₂ * inverseDifference (mass μ₁ ζ₁) (mass μ₁ ζ₂) +
    mass (endpointVariation ⟨μ₂, h₂.1⟩ ⟨μ₁, h₁.1⟩) ζ₂ / mass μ₁ ζ₂ +
    mass μ₂ ζ₂ * inverseDifference (mass μ₁ ζ₂) (mass μ₂ ζ₂)
/-! ## Growth on space-time windows -/

/-- prop:rncont (ii). Ordered endpoints in the T by K window. -/
def timeSpaceBox (T K : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p ∈ timeOrderedQuadruples ∧ p.1 ∈ Icc (-T) T ∧
    p.2.2.1 ∈ Icc (-T) T ∧ p.2.1 ∈ Icc (-K) K ∧
    p.2.2.2 ∈ Icc (-K) K}

/-- eq:rnHolder. Endpoint seminorm at fixed β, including equal times. -/
noncomputable def fixedSeminorm (z : GreenRatio)
    (α γ : Ioc (0 : ℝ) 1) (T K : Ioi (0 : ℝ)) (β : ℝ) : ℝ≥0∞ :=
  (endpointHolderSeminorm α γ (timeSpaceBox T K) (fun q => z (⟨q.1, q.2.1⟩, β)))

/-- eq:rnHoldergap. Endpoints in the window separated by at least δ in time. -/
def timeSpaceGapBox (T K δ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p ∈ strictTimeOrderedQuadruples ∧ p.1 ∈ Icc (-T) T ∧
    p.2.2.1 ∈ Icc (-T) T ∧ p.2.1 ∈ Icc (-K) K ∧
    p.2.2.2 ∈ Icc (-K) K ∧ δ ≤ p.2.2.1 - p.1}

/-- eq:rnHoldergap. Fixed β seminorm with a positive gap. -/
noncomputable def gapSeminorm (z : GreenRatio)
    (α γ : Ioc (0 : ℝ) 1) (T K δ : Ioi (0 : ℝ)) (β : ℝ) : ℝ≥0∞ :=
  (endpointHolderSeminorm α γ (timeSpaceGapBox T K δ)
    (fun q => z (⟨q.1, le_of_lt (show q.1.1 < q.1.2.2.1 from q.2.1)⟩, β)))

/-- cor:growth (ii). Supremum of a signed power at fixed β. -/
noncomputable def fixedTemperaturePowerSup (z : GreenRatio) (a : ℝ)
    (T K : Ioi (0 : ℝ)) (β : ℝ) : ℝ≥0∞ :=
  ⨆ q : ↥(timeSpaceBox T K), ENNReal.ofReal |z (⟨q.1, q.2.1⟩, β)| ^ a

/-- cor:growth (i). Supremum also over the inverse temperature window. -/
noncomputable def windowPowerSup (z : GreenRatio) (a : ℝ)
    (T K B : Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ⨆ q : ↥(timeSpaceBox T K ×ˢ Icc (-(B : ℝ)) (B : ℝ)),
    ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ a

/-- app:top after app-H7, eq:cor:Hgrowth. Joint seminorm including β. -/
noncomputable def jointSeminorm (α γ η : Ioc (0 : ℝ) 1) (Γ : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ))
    (f : ↥Γ → ℝ) : ℝ≥0∞ :=
  ⨆ (p : ↥Γ) (q : ↥Γ) (_ : p ≠ q),
    ENNReal.ofReal (|f p - f q| /
      (|p.1.1.2.2.1 - q.1.1.2.2.1| ^ (α : ℝ) + |p.1.1.1 - q.1.1.1| ^ (α : ℝ) +
        |p.1.1.2.2.2 - q.1.1.2.2.2| ^ (γ : ℝ) + |p.1.1.2.1 - q.1.1.2.1| ^ (γ : ℝ) +
        |p.1.2 - q.1.2| ^ (η : ℝ)))

/-- cor:growth (iii). Reciprocal with infinite cost at nonpositive values. -/
noncomputable def reciprocal (z : ℝ) : ℝ≥0∞ :=
  if z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ (-1 : ℝ)

/-- prop:rncont (ii). Positive window radius, including T = 1. -/
def radius {T : ℝ} (h : 1 ≤ T) : Ioi (0 : ℝ) := ⟨T, zero_lt_one.trans_le h⟩

/-- cor:growth. Positive window radius when the paper requires T > 1. -/
def strictRadius {T : ℝ} (h : 1 < T) : Ioi (0 : ℝ) := ⟨T, zero_lt_one.trans h⟩

/-- thm:jcont. Joint continuity in β, input and both times for the chosen topologies.
The time domain is either the open or the closed time triangle. -/
def JointlyContinuous {X Y A : Type*} (tX : TopologicalSpace X) (tY : TopologicalSpace Y)
    [TopologicalSpace A] (F : ℝ × X × A → Y) : Prop :=
  @Continuous _ _ (@instTopologicalSpaceProd ℝ (X × A) inferInstance
    (@instTopologicalSpaceProd X A tX inferInstance)) tY F

/-- eq:cor:Hgrowth. The strict order in a gap box also permits evaluating Z̃. -/
def orderedEndpoints (q : ↥strictTimeOrderedQuadruples) : ↥timeOrderedQuadruples :=
  ⟨q.1, le_of_lt (show q.1.1 < q.1.2.2.1 from q.2)⟩

/-- cor:growth (iii). Supremum of |Z̃| over ordered endpoints and the β window. -/
noncomputable def windowSup (z : GreenRatio) (T K B : ℝ) : ℝ≥0∞ :=
  ⨆ q : ↥(timeSpaceBox T K ×ˢ Icc (-B) B), ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)|

/-- cor:growth (iii). Supremum of the reciprocal over the same window. -/
noncomputable def windowReciprocalSup (z : GreenRatio) (T K B : ℝ) : ℝ≥0∞ :=
  ⨆ q : ↥(timeSpaceBox T K ×ˢ Icc (-B) B), reciprocal (z (⟨q.1.1, q.2.1.1⟩, q.1.2))

/-- eq:cor:Hgrowth. Joint seminorm with time separation at least δ. -/
noncomputable def windowSeminorm (z : GreenRatio) (T K B δ : ℝ)
    (α γ η : Ioc (0 : ℝ) 1) : ℝ≥0∞ :=
  jointSeminorm α γ η (timeSpaceGapBox T K δ ×ˢ Icc (-B) B)
    (fun q => z (orderedEndpoints ⟨q.1.1, q.2.1.1⟩, q.1.2))

end GreensCDRP.GreensFunction.Reading
