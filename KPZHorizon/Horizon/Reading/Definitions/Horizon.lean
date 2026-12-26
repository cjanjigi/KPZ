module

public import KPZHorizon.Horizon.Reading.Definitions.Heights

/-! # Horizon increments, transformations and jumps

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
The single jump event compares all edges with (0,1). After reflection in drift the
left limit at the opposite drift gives the right-continuous version (KH-E23).
The errata keys refer to campaigns/kpz-horizon/ERRATA.md.

| Source | Lean |
| --- | --- |
| Theorem 1.2 | differenceLogRatio, differenceGammaProfile |
| Theorem 1.3 | horizonJumpEvent |
| Theorem 2.11 | horizonScaledFamily, horizonReflectedFamily |
| Theorem A.1 | pastOutputIncrementSigma, futureWorkloadSigma |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- The Brownian density exp(√2 βB(x) + λβx) in Theorem 1.2. -/
def differenceWeight (β : PositiveTemperature) (lam : ℝ)
    (B : C(ℝ, ℝ)) (x : ℝ) : ℝ :=
  Real.exp (Real.sqrt 2 * β.1 * B x + lam * β.1 * x)

/-- A strictly positive continuous path for the past masses. -/
abbrev PositiveTailIntegralPath :=
  {A : C(ℝ, ℝ) // ∀ y : ℝ, 0 < A y}

/-- The cumulative Brownian weight from −∞ to y, with integrability for every y. -/
def IsDifferenceTailIntegral (β : PositiveTemperature) (lam : ℝ)
    (B : C(ℝ, ℝ)) (A : PositiveTailIntegralPath) : Prop :=
  ∀ y : ℝ,
    IntegrableOn (differenceWeight β lam B) (Set.Iic y) ∧
      A.1 y = ∫ x in Set.Iic y, differenceWeight β lam B x

/-- The positive drift gap λ₂ − λ₁. -/
def differenceDrift (lam : OrderedDrifts 2) : ℝ :=
  lam.1 1 - lam.1 0

/-- The second horizon profile minus the first, over the entire spatial line. -/
def horizonDifference (lam : OrderedDrifts 2) (F : HorizonPath) : C(ℝ, ℝ) :=
  F.1 (lam.1 1) - F.1 (lam.1 0)

/-- The logarithm of the ratio of two positive masses divided by β. -/
def differenceLogRatio (β : PositiveTemperature)
    (A : PositiveTailIntegralPath) : C(ℝ, ℝ) where
  toFun y := β.1⁻¹ * Real.log (A.1 y / A.1 0)
  continuous_toFun := by
    have hratio : ∀ y : ℝ, 0 < A.1 y / A.1 0 :=
      fun y => div_pos (A.2 y) (A.2 0)
    exact continuous_const.mul
      ((A.1.continuous.div_const (A.1 0)).log (fun y => (hratio y).ne'))

/-- A continuous nonnegative path on the half-line. -/
abbrev NonnegativeHalfIntegralPath :=
  {Y : C(ℝ≥0, ℝ) // ∀ y : ℝ≥0, 0 ≤ Y y}

/-- The half-line weight Y obtained by integrating from zero to y. -/
def IsDifferenceHalfIntegral (β : PositiveTemperature) (lam : ℝ)
    (B : C(ℝ, ℝ)) (Y : NonnegativeHalfIntegralPath) : Prop :=
  ∀ y : ℝ≥0,
    IntervalIntegrable (differenceWeight β lam B) volume 0 (y : ℝ) ∧
      Y.1 y = ∫ x in 0..(y : ℝ), differenceWeight β lam B x

/-- The horizon difference restricted to nonnegative spatial arguments. -/
def horizonHalfDifference (lam : OrderedDrifts 2) (F : HorizonPath) : C(ℝ≥0, ℝ) where
  toFun y := horizonDifference lam F (y : ℝ)
  continuous_toFun := (horizonDifference lam F).continuous.comp continuous_subtype_val

/-- The gamma mixture β⁻¹ log(1 + XY) with X > 0 and Y ≥ 0. -/
def differenceGammaProfile (β : PositiveTemperature)
    (X : {x : ℝ // 0 < x}) (Y : NonnegativeHalfIntegralPath) : C(ℝ≥0, ℝ) where
  toFun y := β.1⁻¹ * Real.log (1 + X.1 * Y.1 y)
  continuous_toFun := by
    have hpos : ∀ y : ℝ≥0, 0 < 1 + X.1 * Y.1 y := fun y =>
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg X.2.le (Y.2 y))
    exact continuous_const.mul
      ((continuous_const.add (continuous_const.mul Y.1.continuous)).log
        (fun y => (hpos y).ne'))

/-- The drift process of the horizon increment on the edge from x to y. -/
def horizonEdgePath (F : HorizonPath) (x y : ℝ) :
    CadlagPath ℝ :=
  ⟨fun alpha => F.1 alpha y - F.1 alpha x,
    F.2.continuous_comp
      (show Continuous (fun f : C(ℝ, ℝ) => f y - f x) from by fun_prop)⟩

/-- The jump set of a right-continuous function with left limits. -/
def jumpSet (F : CadlagPath ℝ) : Set ℝ :=
  {t | ¬ ContinuousAt F.1 t}

/-- The candidate jump set Λ is read from the unit edge. -/
def horizonJumpSet (F : HorizonPath) : Set ℝ :=
  jumpSet (horizonEdgePath F 0 1)

/-- The dense jump set is shared by every nondegenerate edge. -/
def horizonJumpEvent : Set HorizonPath :=
  {F | (horizonJumpSet F).Countable ∧ (horizonJumpSet F).Infinite ∧
    Dense (horizonJumpSet F) ∧
    ∀ x y : ℝ, x ≠ y → ∀ lam : ℝ,
      (¬ ContinuousAt (horizonEdgePath F x y).1 lam ↔ lam ∈ horizonJumpSet F)}

/-- The joint limit uses B(2x) + 2λᵢx for the same Brownian path B in all coordinates. -/
def brownianAffineProfiles {k : ℕ} (lam : OrderedDrifts k)
    (B : C(ℝ, ℝ)) : C(ℝ, Fin k → ℝ) :=
  bundleProfiles (fun i =>
    B.comp (linearDriftPath 2) + linearDriftPath (2 * lam.1 i))

/-- The joint horizon at the chosen drifts evaluated at 2x. -/
def horizonTemperatureProfiles {k : ℕ} (lam : OrderedDrifts k)
    (F : HorizonPath) : C(ℝ, Fin k → ℝ) :=
  (profileProjection lam.1 F).comp (linearDriftPath 2)

/-- Brownian scaling followed by addition of the linear drift αx. -/
def temperatureScaling (γ : PositiveTemperature) (α : ℝ)
    (f : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun x := γ.1⁻¹ * f (γ.1 ^ 2 * x) + α * x
  continuous_toFun := (continuous_const.mul
    (f.continuous.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul continuous_id)

/-- The centered profiles of Theorem 1.5(ii) evaluated at 2γ²x. -/
def horizonRescaledProfiles (γ : PositiveTemperature) (α : ℝ)
    {k : ℕ} (lam : OrderedDrifts k) (F : HorizonPath) : C(ℝ, Fin k → ℝ) :=
  bundleProfiles (fun i =>
    (temperatureScaling γ (-γ.1 * α) (F.1 (α + γ.1⁻¹ * lam.1 i))).comp
      (linearDriftPath 2))

/-- Every profile vanishes at the spatial origin. -/
def HasPinnedProfiles {ι : Type*} (f : ι → C(ℝ, ℝ)) : Prop :=
  ∀ i, f i 0 = 0

/-- Simultaneous pinning and strict increment order over every pair of slopes. -/
def horizonFullEvent : Set HorizonPath :=
  {F | HasPinnedProfiles F.1 ∧
    ∀ l₁ l₂ : ℝ, l₁ < l₂ → HasSmallerIncrements (F.1 l₁) (F.1 l₂)}

/-- The left limit H at direction l in the compact-open topology (KH-E23). -/
def horizonLeftProfile (F : HorizonPath) (l : ℝ) : C(ℝ, ℝ) :=
  Function.leftLim F.1 l

/-- Recenter every profile at spatial position a. -/
def horizonReanchorFamily (a : ℝ) (F : HorizonPath) : ℝ → C(ℝ, ℝ) :=
  fun l => reanchorPath a (F.1 l)

/-- Apply the Brownian scaling and drift change at each slope. -/
def horizonScaledFamily (γ : PositiveTemperature) (α : ℝ)
    (F : HorizonPath) : ℝ → C(ℝ, ℝ) :=
  fun l => temperatureScaling γ α (F.1 l)

/-- Read the horizon at the transformed direction γλ + α. -/
def horizonReindexedFamily (γ : PositiveTemperature) (α : ℝ)
    (F : HorizonPath) : ℝ → C(ℝ, ℝ) :=
  fun l => F.1 (γ.1 * l + α)

/-- Adjacent differences along a finite list of drifts. -/
def horizonDriftIncrements {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (F : HorizonPath) : Fin n → C(ℝ, ℝ) :=
  fun i => F.1 (lam i.succ) - F.1 (lam i.castSucc)

/-- The output tuples of strictly positive slopes. -/
def positiveOutputs (n : ℕ) : Set (Fin n → PinnedPath) := orderedOutputs n (Set.Ioi 0)

/-- The residual R has the opposite workload correction to D. -/
def residual (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) : ℝ :=
  p.1.1 y + workload β p 0 - workload β p y

/-- The workload path Q satisfies the queue formula at every point. -/
def IsWorkload (β : PositiveTemperature) (B Y : PinnedPath) (Q : C(ℝ, ℝ)) : Prop :=
  ∃ p : QueueInput β, p.1 = (B, Y) ∧ ∀ y : ℝ, Q y = workload β p y

/-- The residual profile R satisfies the queue formula at every point. -/
def IsResidual (β : PositiveTemperature) (B Y R : PinnedPath) : Prop :=
  ∃ p : QueueInput β, p.1 = (B, Y) ∧ ∀ y : ℝ, R y = residual β p y

/-- The new inverse temperature βγ in the scaling relation. -/
def temperatureProduct (β γ : PositiveTemperature) : PositiveTemperature :=
  ⟨β.1 * γ.1, mul_pos β.2 γ.2⟩

/-- Read a single coordinate of a vector-valued profile. -/
def profileCoordinate {ι : Type*} (i : ι) (f : C(ℝ, ι → ℝ)) : C(ℝ, ℝ) :=
  (ContinuousMap.eval i).comp f

/-- The residual from each queue drives the next line (KH-E58). -/
def IsMultilineUpdate (β : PositiveTemperature) {n : ℕ}
    (B : PinnedPath) (Y : Fin n → PinnedPath)
    (C : Fin (n + 1) → PinnedPath) (Ybar : Fin n → PinnedPath) : Prop :=
  C 0 = B ∧ ∀ i : Fin n,
    IsResidual β (C i.castSucc) (Y i) (C i.succ) ∧
      IsDeparture β (C i.castSucc) (Y i) (Ybar i)

/-- The parameter indices where inverse temperature is positive and drifts increase. -/
abbrev ValidParameterIndices {k : ℕ} (βN : ℕ → ℝ) (lamN : ℕ → Fin k → ℝ) :=
  {N : ℕ // 0 < βN N ∧ StrictMono (lamN N)}

/-- The state of the chain is an ordered tuple with strictly positive slopes. -/
abbrev QueueChainState (n : ℕ) := {η : Fin n → PinnedPath // η ∈ positiveOutputs n}

/-- A pinned continuous driver with left slope zero. -/
abbrev ZeroSlopeDriver := {B : PinnedPath // HasLeftSlope B 0}

/-- The driver has the law of a standard two-sided Brownian motion. -/
def IsStandardDriverLaw (W : Measure ZeroSlopeDriver) : Prop :=
  IsProbabilityMeasure W ∧ IsTwoSidedBrownianReal (fun B : ZeroSlopeDriver => B.1.1) W

/-- Every departure in one step uses the same driver B. -/
def IsQueueUpdate (β : PositiveTemperature) {n : ℕ}
    (B : PinnedPath) (η ζ : Fin n → PinnedPath) : Prop :=
  ∀ i : Fin n, IsDeparture β B (η i) (ζ i)

/-- The kernel of a measurable common-driver update with a standard Brownian driver. -/
def IsQueueKernel (β : PositiveTemperature) (n : ℕ)
    (κ : Kernel (QueueChainState n) (QueueChainState n)) : Prop :=
  ∃ W : Measure ZeroSlopeDriver, IsStandardDriverLaw W ∧
    ∃ T : ZeroSlopeDriver × QueueChainState n → QueueChainState n,
      Measurable T ∧ (∀ p, IsQueueUpdate β p.1.1 p.2.1 (T p).1) ∧
        ∀ η, κ η = Measure.map (fun B => T (B, η)) W

/-- The reflected horizon uses the left profile at the opposite slope (KH-E23). -/
def horizonReflectedFamily (F : HorizonPath) : ℝ → C(ℝ, ℝ) :=
  fun lam =>
    ⟨fun x => horizonLeftProfile F (-lam) (-x),
      (horizonLeftProfile F (-lam)).continuous.comp continuous_neg⟩

/-- The whole recentered increment process has a law independent of its origin. -/
def HasStationaryIncrements {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ a : ℝ, IdentDistrib
    (fun (ω : Ω) (t : ℝ) => X (t + a) ω - X a ω)
    (fun (ω : Ω) (t : ℝ) => X t ω - X 0 ω) P P

/-- The increment from s to t strictly exceeds ε. -/
def incrementExceedanceEvent {Ω : Type*} (X : ℝ → Ω → ℝ)
    (s t ε : ℝ) : Set Ω :=
  {ω | ε < X t ω - X s ω}

/-- The real-valued process in the drift λ at a fixed position y. -/
def horizonDriftProcess (y : ℝ) : ℝ → HorizonPath → ℝ :=
  fun lam F => F.1 lam y

/-- All drifts are continuity points of the process at spatial coordinate y. -/
def horizonDriftContinuityEvent (y : ℝ) : Set HorizonPath :=
  {F | Continuous (fun lam : ℝ => horizonDriftProcess y lam F)}

/-- Multiplication of every horizon height by β, without changing the drift index. -/
def horizonHeightScaledPath (β : PositiveTemperature)
    (H : HorizonPath) : HorizonPath :=
  ⟨fun lam => β.1 • H.1 lam, IsCadlag.const_smul β.1 H.2⟩

/-- The σ-field of past output increments measured from the cut (KH-E57). -/
abbrev pastOutputIncrementSigma {Ω : Type*} (R D : Ω → PinnedPath) (y : ℝ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun (ω : Ω) (x : Set.Iic y) =>
      (R ω (x : ℝ) - R ω y, D ω (x : ℝ) - D ω y))
    (inferInstance : MeasurableSpace (Set.Iic y → ℝ × ℝ))

/-- The σ-field of future workload values from the cut onward. -/
abbrev futureWorkloadSigma {Ω : Type*} (Q : Ω → C(ℝ, ℝ)) (y : ℝ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun (ω : Ω) (t : Set.Ici y) => Q ω (t : ℝ))
    (inferInstance : MeasurableSpace (Set.Ici y → ℝ))

end

end KPZHorizon.Horizon.Reading
