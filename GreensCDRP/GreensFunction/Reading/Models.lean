module

public import GreensCDRP.GreensFunction.Reading.Setting
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.HasLaw

/-! # Time shifts, Brownian paths and the canonical product

T. Alberts, C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*The Green’s function of the parabolic Anderson model and the continuum directed polymer*
(arXiv:2208.11255v3). These are the additional spaces used to realize the hypotheses
of the companion KPZ results with the same space-time white noise.

| Source | Lean |
| --- | --- |
| KPZ sec:notation | IsTwoSidedBrownian, IsBrownianWithDrift |
| KPZ sec:prob-space and app:RDS | HeatModel, NoiseBase, RealizesTimeShifts |
| KPZ app:stscc | LatticeAction |
| KPZ sec:setting, KPZ horizon thm:Busedrift | InitialSetting, HasHorizonInputLaw |

Time shifts are indexed by ℝ. The slab endpoints may be infinite. Coordinate indices
start at zero and the Brownian paths have variance one per unit length.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GreensCDRP.GreensFunction.Reading

/-! ## Brownian coordinates and initial data -/

/-- KPZ `sec:notation`. The restrictions to the positive and negative rays are
independent standard Brownian motions run outwards from zero. -/
def IsTwoSidedBrownian {Ω : Type*} [MeasurableSpace Ω] (B : Ω → C(ℝ, ℝ))
    (P : Measure Ω) : Prop :=
  IsBrownianReal (fun t ω => B ω (t : ℝ)) P ∧
  IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P ∧
  IndepFun (fun ω (t : ℝ≥0) => B ω (t : ℝ)) (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P

/-- KPZ `sec:notation`. A countable family of continuous real paths indexed from zero. -/
abbrev BrownianCoordinates := ℕ → C(ℝ, ℝ)

/-- KPZ `sec:prob-space`. Pair a white noise with an independent Brownian initial path. -/
structure InitialSetting {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  /-- The space-time noise. -/
  W : SpaceTimeNoise Ω
  /-- The initial height. -/
  B : Ω → C(ℝ, ℝ)
  /-- The noise law under P. -/
  white : IsWhiteNoise P W
  /-- The two-sided Brownian law under P. -/
  brownian : IsTwoSidedBrownian B P
  /-- Independence from the entire family of noise coordinates. -/
  independent : IndepFun B (fun ω h => W h ω) P

/-- KPZ `sec:notation`. The deterministic path of slope m through zero. -/
noncomputable def driftPath (m : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x => m * x, continuous_const.mul continuous_id⟩

/-- KPZ `sec:notation`. Removing drift m and scaling by 1/√d gives standard Brownian motion. -/
def IsBrownianWithDrift {Ω : Type*} [MeasurableSpace Ω] (B : Ω → C(ℝ, ℝ))
    (P : Measure Ω) (d m : ℝ) : Prop :=
  0 < d ∧ IsTwoSidedBrownian (fun ω => (Real.sqrt d)⁻¹ • (B ω - driftPath m)) P

/-- KPZ `sec:notation`. Continuous paths pinned at the origin. -/
abbrev PinnedPath := {f : C(ℝ, ℝ) // f 0 = 0}

/-- KPZ horizon, `thm:Busedrift`, G9. Strictly increasing drifts. -/
abbrev OrderedDrifts (n : ℕ) := {lam : Fin n → ℝ // StrictMono lam}

/-- KPZ horizon, `thm:Busedrift`, G9. Law ν of the drifted inputs. -/
def IsDriftLaw {n : ℕ} (lam : OrderedDrifts n) (ν : Measure (Fin n → PinnedPath)) : Prop :=
  IsProbabilityMeasure ν ∧
  iIndepFun (fun i (Y : Fin n → PinnedPath) => (Y i).1) ν ∧
  ∀ i : Fin n, IsBrownianWithDrift (fun Y : Fin n → PinnedPath => (Y i).1) ν 1 (lam.1 i)

/-- KPZ horizon, `thm:Busedrift`, G9. Pinned driver of slope zero at −∞. -/
abbrev ZeroSlopeDriver := {B : PinnedPath // Tendsto (fun x => B.val x / x) atBot (𝓝 0)}

/-- KPZ horizon, `thm:Busedrift`, G9. Standard two-sided Brownian driver. -/
def IsDriverLaw (ν : Measure ZeroSlopeDriver) : Prop :=
  IsProbabilityMeasure ν ∧ IsTwoSidedBrownian (fun B : ZeroSlopeDriver => B.val.val) ν

/-- KPZ horizon, `thm:Busedrift`, G9. The pinned path B has drift a and the paths Y have
ordered drifts λ. Each of B and the driver D is independent of Y. The triple is independent
of the dual coordinate φ. -/
def HasHorizonInputLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TestDual)
    {n : ℕ} (lam : OrderedDrifts n) (a : ℝ) (B : Ω → PinnedPath)
    (Y : Ω → Fin n → PinnedPath) (D : Ω → ZeroSlopeDriver) : Prop :=
  Measurable B ∧ Measurable Y ∧ Measurable D ∧
  IsBrownianWithDrift (fun ω => (B ω).1) P 1 a ∧
  IsDriftLaw lam (Measure.map Y P) ∧ HasLaw Y (Measure.map Y P) P ∧
  IndepFun B Y P ∧ IsTwoSidedBrownian (fun ω => (D ω).1.1) P ∧
  IndepFun D Y P ∧ IsDriverLaw (Measure.map D P) ∧
  (∀ i : Fin n,
    IsBrownianWithDrift (fun ω => (Y ω i).1) P 1 (lam.1 i) ∧
    IndepFun B (fun ω => Y ω i) P) ∧
  IndepFun (fun ω => (B ω, Y ω, D ω)) φ P

/-! ## Spatial and temporal translations -/

/-- KPZ `app:stscc`. Measurable action of ℤᵈ by invertible shifts. -/
structure LatticeAction (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- The transformation indexed by k. -/
  shift : (Fin d → ℤ) → Ω ≃ᵐ Ω
  /-- The zero vector acts trivially. -/
  identity : ∀ ω, shift 0 ω = ω
  /-- Composing translations adds their indices. -/
  composition : ∀ k l ω, shift k (shift l ω) = shift (k + l) ω

/-- KPZ `app:stscc`. Each coordinate generator preserves the Borel product measure. -/
def PreservesGenerators {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : LatticeAction d Ω) : Prop :=
  ∀ i : Fin d, MeasurePreserving (T.shift (Pi.single i 1)) P P

/-- KPZ `sec:prob-space`, S7 and S9. The stochastic heat equation on a complete
probability space with a continuous time translation at each fixed time. -/
structure HeatModel (Ω : Type*) [MeasurableSpace Ω] where
  /-- Topology of the sample space. -/
  topology : TopologicalSpace Ω
  /-- The sample space is Polish. -/
  polish : letI := topology; PolishSpace Ω
  /-- The ambient σ-field contains the Borel events. -/
  borel_le : letI := topology; borel Ω ≤ ‹MeasurableSpace Ω›
  /-- The law of the sample. -/
  probability : Measure Ω
  /-- Total mass is one. -/
  probabilityLaw : IsProbabilityMeasure probability
  /-- The law is complete. -/
  complete : probability.IsComplete
  /-- Space-time white noise. -/
  noise : SpaceTimeNoise Ω
  /-- The Gaussian law and covariance of the noise. -/
  white : IsWhiteNoise probability noise
  /-- The normalized continuous Green field. -/
  green : GreenField Ω
  /-- The field has the chaos expansion driven by this noise. -/
  chaos : IsNormalizedGreenField probability noise green
  /-- Time translations with measurable inverses. -/
  timeShift : ℝ → Ω ≃ᵐ Ω
  /-- Zero acts as the identity. -/
  identity : ∀ ω, timeShift 0 ω = ω
  /-- Time shifts compose by addition. -/
  composition : ∀ u v ω, timeShift (u + v) ω = timeShift u (timeShift v ω)
  /-- Continuity at each fixed u. -/
  continuous : ∀ u, letI := topology; Continuous (timeShift u)
  /-- Every translation preserves the law. -/
  preserving : ∀ u, MeasurePreserving (timeShift u) probability probability
  /-- S9 for a fixed time and test, with the inverse translation on tests. -/
  covariance : ∀ (u : ℝ) (f g : planeL2),
    (g : ℝ × ℝ → ℝ) =ᵐ[volume] shiftFun (-u) 0 f →
    (fun ω => noise f (timeShift u ω)) =ᵐ[probability] noise g

/-- KPZ `app:RDS`. Time translations and the σ-fields of the noise in time slabs. -/
structure NoiseBase {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) where
  /-- The base flow. -/
  theta : ℝ → Ω → Ω
  /-- Zero acts as the identity. -/
  identity : ∀ ω, theta 0 ω = ω
  /-- The group law holds pointwise. -/
  composition : ∀ s t ω, theta (s + t) ω = theta s (theta t ω)
  /-- Every shift preserves the law. -/
  preserving : ∀ t, MeasurePreserving (theta t) P P
  /-- The slab σ-field between a and b. -/
  slab : EReal → EReal → MeasurableSpace Ω
  /-- Slab events belong to the ambient σ-field. -/
  inclusion : ∀ a b, slab a b ≤ mΩ
  /-- Slabs with ordered endpoints contain all measurable null events. -/
  augmentation : ∀ (a b : EReal) (A : Set Ω), a ≤ b → MeasurableSet A →
    P A = 0 → MeasurableSet[slab a b] A
  /-- Nested intervals give nested σ-fields. -/
  monotone : ∀ a b c d, a ≤ c → d ≤ b → slab c d ≤ slab a b
  /-- Translating a slab moves both endpoints. -/
  translation : ∀ (t : ℝ) a b,
    MeasurableSpace.comap (theta t) (slab a b) = slab (a + t) (b + t)
  /-- Past and future are independent at each cut. -/
  independent : ∀ t : ℝ, Indep (slab ⊥ t) (slab t ⊤) P
  /-- Symmetric finite windows generate the full noise field. -/
  exhaustion : (⨆ n : ℕ, slab (-(n : EReal)) n) = slab ⊥ ⊤
  /-- Finite past windows generate the past at zero. -/
  past : (⨆ n : ℕ, slab (-(n : EReal)) 0) = slab ⊥ 0

/-- KPZ `app:RDS`. Mixing for events in the full noise σ-field, in continuous time. -/
def IsMixingOnNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (B : NoiseBase P) : Prop :=
  ∀ A : Set Ω, MeasurableSet[B.slab ⊥ ⊤] A →
  ∀ C : Set Ω, MeasurableSet[B.slab ⊥ ⊤] C →
    Tendsto (fun u : ℝ => P (A ∩ B.theta u ⁻¹' C)) atTop (𝓝 (P A * P C))

/-- KPZ `sec:prob-space`, `app:RDS`. Both models use the same time shifts and white noise.
Under G9 Q3, empty and reversed intervals have just the null σ-field. The full slab is the
ambient σ-field on the completed dual and the noise σ-field on the completed product. -/
def RealizesTimeShifts {Ω : Type*} [TopologicalSpace Ω]
    (fullSlab : MeasurableSpace Ω) [MeasurableSpace Ω]
    {P : Measure Ω} (W : SpaceTimeNoise Ω) (θ : ℝ → Ω → Ω)
    (M : HeatModel Ω) (B : NoiseBase P) : Prop :=
  M.topology = (inferInstance : TopologicalSpace Ω) ∧
  M.probability = P ∧ M.noise = W ∧
  (∀ (u : ℝ) (ω : Ω), M.timeShift u ω = θ u ω) ∧
  (∀ (u : ℝ) (ω : Ω), B.theta u ω = θ u ω) ∧
  (∀ (a b : EReal) (hab : a < b), B.slab a b = noiseSigma P W a b hab) ∧
  (∀ a b : EReal, ¬ a < b → B.slab a b = nullSigmaAlgebra P) ∧
  B.slab ⊥ ⊤ = fullSlab ∧ IsMixingOnNoise B

end GreensCDRP.GreensFunction.Reading
