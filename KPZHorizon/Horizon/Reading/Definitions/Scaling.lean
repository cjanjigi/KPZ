module

public import KPZHorizon.Horizon.Reading.Definitions.Polymer
public import KPZHorizon.Horizon.Reading.Definitions.Horizon

/-! # Chaos expansions, scaling and boundary data

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
The target SHE uses the same space-time noise at all scales. The rescaled kernel has
ordered endpoints on its support (KH-E45). Level differences are differences of floors.
The errata keys refer to campaigns/kpz-horizon/ERRATA.md.

| Source | Lean |
| --- | --- |
| Lemma 3.6 | sdChaosKernel, sdChaosTerm |
| Theorem 3.9 and its proof | scaledOcyKernel, scaledChaosKernel, IsScaledStripIsometry |
| Lemma 3.10 | IsScaledBoundaryValue, IsIndependentOfEachKernel |
| Proposition 4.1 | IsNormalizedSdBoundary |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- The semi-discrete white noise has L² covariance with respect to its base measure. -/
def IsWhiteNoise {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) : Prop :=
  IsIsonormalProcess P W

/-- The multiple integral on disjoint rectangles is the product of the noise evaluations. -/
def IsOffDiagonalMultipleWienerIntegral {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i))
    (hAf : ∀ i, μ (A i) ≠ ∞)
    (hAp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A) ≠ ∞),
    Pairwise (Function.onFun Disjoint A) →
    (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω

/-- Counting measure on the levels times Lebesgue measure on the line. -/
def sdNoiseMeasure : Measure (ℤ × ℝ) :=
  Measure.count.prod volume

/-- A multiple Wiener integral over the semi-discrete noise space. -/
abbrev SdMultipleIntegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ) (k : ℕ) :=
  {I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) →L[ℝ] Lp ℝ 2 P //
    IsWhiteNoise sdNoiseMeasure P W ∧
      IsOffDiagonalMultipleWienerIntegral sdNoiseMeasure P W k I}

/-- The argument times of the Wiener kernel are strictly ordered. -/
def orderedDomain {T : Type*} (τ : T → ℝ) (k : ℕ) : Set (Fin k → T) :=
  {q | StrictMono (fun i => τ (q i))}

/-- The kernel support has ordered levels and strictly increasing times. -/
def sdChaosDomain (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints) :
    Set (Fin k → ℤ × ℝ) :=
  {z | (fun i => (z i).1) ∈ levelSimplex k mn.1.1 mn.1.2 ∧
    z ∈ orderedDomain Prod.snd k ∧
    (∀ i, xy.1.1 < (z i).2 ∧ (z i).2 < xy.1.2)}

/-- The transition product on the semi-discrete time simplex, extended by zero. -/
def sdChaosKernel (k : ℕ) (mn : LevelInterval)
    (xy : OrderedEndpoints) (z : Fin k → ℤ × ℝ) : ℝ :=
  (sdChaosDomain k mn xy).indicator (fun z =>
    ∏ i : Fin (k + 1),
      poissonMass
        (withEndpoints k mn.1.1 mn.1.2 (fun j => (z j).1) i.succ -
          withEndpoints k mn.1.1 mn.1.2 (fun j => (z j).1) i.castSucc)
        (withEndpoints k xy.1.1 xy.1.2 (fun j => (z j).2) i.succ -
          withEndpoints k xy.1.1 xy.1.2 (fun j => (z j).2) i.castSucc)) z

/-- The kth multiple integral in the expansion of Y. -/
def sdChaosTerm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (k : ℕ) {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ}
    (I : SdMultipleIntegral P W k)
    (mn : LevelInterval) (xy : OrderedEndpoints)
    (hK : MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure))) : Lp ℝ 2 P :=
  I.1 (hK.toLp (sdChaosKernel k mn xy))

/-- The remainder after the partial sum of orders strictly below k. -/
def sdChaosRemainder {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ)) (γ : InverseTemperature)
    (mn : LevelInterval) (xy : OrderedEndpoints)
    {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ} (I : (l : ℕ) → SdMultipleIntegral P W l)
    (hK : ∀ l, MemLp (sdChaosKernel l mn xy) 2
      (Measure.pi (fun _ : Fin l => sdNoiseMeasure))) (k : ℕ) (ω : Ω) : ℝ :=
  normalizedKernel (fun r => B r ω) γ mn xy -
    ∑ l ∈ Finset.range k,
      γ.1 ^ l * (sdChaosTerm P l (I l) mn xy (hK l) : Ω → ℝ) ω

/-- The L² indicator of a row interval from a to b. -/
def sdRowInterval (r : ℤ) (a b : ℝ) : Lp ℝ 2 sdNoiseMeasure :=
  indicatorConstLp 2
    ((measurableSet_singleton r).prod (measurableSet_Ioc (a := a) (b := b)))
    (by simp [sdNoiseMeasure, Measure.prod_prod]) (1 : ℝ)

/-- Each set of positive mass contains a subset of strictly smaller positive mass. -/
def IsAtomlessMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∀ s, MeasurableSet s → 0 < μ s →
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s

/-- The signed indicator of the interval between 0 and u in a given row. -/
def signedSdRowInterval (r : ℤ) (u : ℝ) : Lp ℝ 2 sdNoiseMeasure :=
  sdRowInterval r 0 u - sdRowInterval r u 0

/-- The embedding into white noise on unit strips. -/
def stripLift (f : ℤ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  f (⌊z.1⌋, z.2)

/-- The lift of the semi-discrete chaos kernel to the strips. -/
def stripChaosKernel (k : ℕ) (mn : LevelInterval)
    (xy : OrderedEndpoints) (z : Fin k → ℝ × ℝ) : ℝ :=
  sdChaosKernel k mn xy (fun i => (⌊(z i).1⌋, (z i).2))

/-- The centered Poisson density p_N after multiplying by √N. -/
def scaledPoisson (N : ℕ+) (t y s x : ℝ) : ℝ :=
  Real.sqrt (N : ℝ) * poissonMass
    (⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋)
    ((t - s) * (N : ℝ) + Real.sqrt (N : ℝ) * (y - x))

/-- Space-time rescaling uses Brownian coordinate Nt + √N y (KH-E45). -/
def ocyBrownianCoordinate (N : ℕ+) (t y : ℝ) : ℝ :=
  t * (N : ℝ) + y * Real.sqrt (N : ℝ)

/-- The inverse shear for coupling row noise to the same white noise at every N. -/
def ocyNoiseShearInv (N : ℕ+) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (N : ℝ), ocyBrownianCoordinate N z.1 z.2)

/-- The scaled strip embedding of the Brownian rows into space-time. -/
def scaledStripLift (N : ℕ+) (f : ℤ × ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  (N : ℝ) ^ (3 / 4 : ℝ) * stripLift f (ocyNoiseShearInv N z)

/-- The shear in the proof of Theorem 3.9 realizes every strip isometry S_N (KH-E46). -/
def IsScaledStripIsometry (S : ℕ+ → Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] PlaneL2) : Prop :=
  ∀ (N : ℕ+) (f : Lp ℝ 2 sdNoiseMeasure),
    (S N f : ℝ × ℝ → ℝ) =ᵐ[volume] scaledStripLift N (f : ℤ × ℝ → ℝ)

/-- At each scale the independent Brownian rows are evaluations of one W (KH-E46). -/
def IsBrownianRowCoupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : SpaceTimeNoise Ω)
    (S : ℕ+ → Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] PlaneL2)
    (B : ℕ+ → ℤ → Ω → C(ℝ, ℝ)) : Prop :=
  (∀ (N : ℕ+) (r : ℤ), Measurable (B N r)) ∧
    (∀ (N : ℕ+) (r : ℤ), IsTwoSidedBrownianReal (B N r) P) ∧
    (∀ N : ℕ+, iIndepFun (B N) P) ∧
    ∀ (N : ℕ+) (r : ℤ) (u : ℝ),
      (fun ω => B N r ω u) =ᵐ[P] W (S N (signedSdRowInterval r u))

/-- The initial time s of the polymer in Theorem 3.9. -/
def initialTime (p : ↥strictTimeOrderedQuadruples) : ℝ := p.1.1

/-- The initial position x at time s in Theorem 3.9 (KH-E45). -/
def initialPosition (p : ↥strictTimeOrderedQuadruples) : ℝ := p.1.2.1

/-- The terminal time t of the polymer in Theorem 3.9. -/
def terminalTime (p : ↥strictTimeOrderedQuadruples) : ℝ := p.1.2.2.1

/-- The terminal position y at time t in Theorem 3.9 (KH-E45). -/
def terminalPosition (p : ↥strictTimeOrderedQuadruples) : ℝ := p.1.2.2.2

/-- The rescaled kernel Z_N is zero for reversed Brownian coordinates (KH-E45). -/
def scaledOcyKernel (B : BrownianRows) (γ : InverseTemperature)
    (N : ℕ+) (p : ↥strictTimeOrderedQuadruples) : ℝ :=
  if h : ocyBrownianCoordinate N (initialTime p) (initialPosition p) ≤
      ocyBrownianCoordinate N (terminalTime p) (terminalPosition p) then
    Real.sqrt (N : ℝ) * normalizedKernel B γ
      ⟨(⌊initialTime p * (N : ℝ)⌋, ⌊terminalTime p * (N : ℝ)⌋),
        Int.floor_le_floor (mul_le_mul_of_nonneg_right p.2.le (Nat.cast_nonneg N.val))⟩
      ⟨(ocyBrownianCoordinate N (initialTime p) (initialPosition p),
        ocyBrownianCoordinate N (terminalTime p) (terminalPosition p)), h⟩
  else 0

/-- Both Z and each Z_N are jointly measurable in the endpoints and the sample (§3). -/
def HasMeasurableKernels {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) (βN : ℕ+ → InverseTemperature)
    (B : ℕ+ → ℤ → Ω → C(ℝ, ℝ)) (Z : NormalizedGreenField Ω) : Prop :=
  Measurable (fun q : ↥strictTimeOrderedQuadruples × Ω => sheGreen (Z q.2) β q.1) ∧
    ∀ N : ℕ+, Measurable (fun q : ↥strictTimeOrderedQuadruples × Ω =>
      scaledOcyKernel (fun r => B N r q.2) (βN N) N q.1)

/-- One boundary profile is independent of each Z_N and separately of Z (Lemma 3.10, KH-E51). -/
def IsIndependentOfEachKernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : ℝ) (βN : ℕ+ → InverseTemperature)
    (B : ℕ+ → ℤ → Ω → C(ℝ, ℝ)) (Z : NormalizedGreenField Ω) (f : Ω → ℝ → ℝ) : Prop :=
  (∀ N : ℕ+, IndepFun f (fun ω p =>
    scaledOcyKernel (fun r => B N r ω) (βN N) N p) P) ∧
    IndepFun f (fun ω => Zₛ(Z ω, β)) P

/-- The support requires order of the levels and the Brownian coordinates (KH-E49). -/
def scaledChaosDomain (k : ℕ) (N : ℕ+)
    (p : ↥strictTimeOrderedQuadruples) : Set (Fin k → ℝ × ℝ) :=
  {z | let q := withEndpoints k
        (initialTime p, initialPosition p) (terminalTime p, terminalPosition p) z
    ∀ i : Fin (k + 1),
      ⌊(q i.castSucc).1 * (N : ℝ)⌋ ≤ ⌊(q i.succ).1 * (N : ℝ)⌋ ∧
      ocyBrownianCoordinate N (q i.castSucc).1 (q i.castSucc).2 ≤
        ocyBrownianCoordinate N (q i.succ).1 (q i.succ).2}

/-- The product of rescaled Poisson factors over the coupled support. -/
def scaledChaosKernel (k : ℕ) (N : ℕ+)
    (p : ↥strictTimeOrderedQuadruples) (z : Fin k → ℝ × ℝ) : ℝ :=
  (scaledChaosDomain k N p).indicator (fun z =>
    let q := withEndpoints k
      (initialTime p, initialPosition p) (terminalTime p, terminalPosition p) z
    ∏ i : Fin (k + 1), scaledPoisson N (q i.succ).1 (q i.succ).2
      (q i.castSucc).1 (q i.castSucc).2) z

/-- The order-k contribution for the scaled polymer in the common Wiener chaos. -/
def scaledChaosTerm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (N : ℕ+) (p : ↥strictTimeOrderedQuadruples)
    (hK : MemLp (scaledChaosKernel k N p) 2 volume) : Lp ℝ 2 P :=
  I (hK.toLp (scaledChaosKernel k N p))

/-- The order-k heat-kernel term in the same Wiener chaos. -/
def greenChaosTerm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (p : ↥strictTimeOrderedQuadruples)
    (hK : MemLp (chaosDensity k (initialTime p) (initialPosition p)
      (terminalTime p) (terminalPosition p)) 2 volume) :
    Lp ℝ 2 P :=
  I (hK.toLp (chaosDensity k (initialTime p) (initialPosition p)
      (terminalTime p) (terminalPosition p)))

/-- The expected boundary height is finite and grows at most exponentially. -/
def HasBoundaryMeanGrowth {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ → ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ x : ℝ,
    Integrable (fun ω => f ω x) P ∧
      (∫ ω, f ω x ∂P) ≤ Real.exp (α * |x|)

/-- The scaled boundary value includes integrability up to the moving endpoint. -/
def IsScaledBoundaryValue (B : BrownianRows) (γ : InverseTemperature)
    (N : ℕ+) (t y : ℝ) (ht : 0 < t) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  IntegrableOn (fun x => f x * scaledOcyKernel B γ N ⟨(0, x, t, y), ht⟩)
    (Set.Iic (t * Real.sqrt (N : ℝ) + y)) ∧
  v = ∫ x in Set.Iic (t * Real.sqrt (N : ℝ) + y),
    f x * scaledOcyKernel B γ N ⟨(0, x, t, y), ht⟩

/-- The gap in levels is the difference of the two endpoint floors. -/
def gridLevelGap (N : ℕ+) (s t : ℝ) : ℤ :=
  ⌊(N : ℝ) * t⌋ - ⌊(N : ℝ) * s⌋

/-- The simplex cut out by the level floors at resolution N. -/
def flooredSimplex (k : ℕ) (N : ℕ+) (m : ℤ) : Set (Fin k → ℝ) :=
  {v | (∀ i, 0 < v i) ∧ ∑ i : Fin k, ⌊(N : ℝ) * v i⌋ ≤ m}

/-- The product weight in the discrete simplex estimate. -/
def flooredWeight (k : ℕ) (N : ℕ+) (m : ℤ)
    (v : flooredSimplex k N m) : ℝ :=
  (∏ i : Fin k, Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * v.val i⌋ 1 : ℤ))) *
    Real.sqrt ((N : ℝ) / (max (m - ∑ i : Fin k, ⌊(N : ℝ) * v.val i⌋) 1 : ℤ))

/-- The discrete simplex weight extended by zero off its support. -/
def flooredDensity (k : ℕ) (N : ℕ+) (m : ℤ) (v : Fin k → ℝ) : ℝ := by
  classical
  exact if h : v ∈ flooredSimplex k N m then flooredWeight k N m ⟨v, h⟩ else 0

/-- The discrete density with the endpoint level gap for the interval from s to t. -/
def gridDensity (k : ℕ) (N : ℕ+) (s t : ℝ) (v : Fin k → ℝ) : ℝ :=
  flooredDensity k N (gridLevelGap N s t) v

/-- The open simplex on a time interval of length L. -/
def positiveSimplex (k : ℕ) (L : ℝ) : Set (Fin k → ℝ) :=
  {v | (∀ i, 0 < v i) ∧ ∑ i : Fin k, v i < L}

/-- The limiting density multiplies inverse square roots of all k + 1 gaps. -/
def limitWeight (k : ℕ) (L : ℝ) (v : positiveSimplex k L) : ℝ :=
  (∏ i : Fin k, 1 / Real.sqrt (v.val i)) / Real.sqrt (L - ∑ i : Fin k, v.val i)

/-- The limiting simplex weight extended by zero. -/
def limitDensity (k : ℕ) (L : ℝ) (v : Fin k → ℝ) : ℝ := by
  classical
  exact if h : v ∈ positiveSimplex k L then limitWeight k L ⟨v, h⟩ else 0

/-- The vector of profiles exp(βH) at the chosen drifts. -/
def horizonExpProjection (β : PositiveTemperature) {k : ℕ}
    (lam : Fin k → ℝ) (F : HorizonPath) : C(ℝ, Fin k → ℝ) :=
  bundleProfiles (fun i => expProfile β (F.1 (lam i)))

/-- The partition function weighted by the initial profile at the starting point. -/
def boundaryWeight (B : BrownianRows) (β : InverseTemperature) (n : ℤ)
    (hn : 0 ≤ n) (f : ℝ → ℝ) (y : ℝ) (x : Set.Iic y) : ℝ :=
  f x.1 * (partitionFunction B β ⟨(0, n), hn⟩ ⟨(x.1, y), x.2⟩).1

/-- The boundary integral must exist when a path enters a nonnegative level. -/
def HasBoundaryIntegral (B : BrownianRows) (β : InverseTemperature) (n : ℤ)
    (f : ℝ → ℝ) (y : ℝ) : Prop :=
  -1 ≤ n ∧ ∀ hn : 0 ≤ n,
    Integrable (boundaryWeight B β n hn f y)
      (volume.comap (Subtype.val : Set.Iic y → ℝ))

/-- Each endpoint satisfies the boundary integral conditions. -/
def HasBoundaryPathIntegrals (B : BrownianRows) (β : InverseTemperature) (n : ℤ)
    (f : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, HasBoundaryIntegral B β n f y

/-- The partition function with boundary f agrees with f on the initial level −1. -/
def boundaryPartition (B : BrownianRows) (β : InverseTemperature) (n : ℤ) (f : ℝ → ℝ)
    (y : ℝ) (h : HasBoundaryIntegral B β n f y) :
    {z : ℝ // (n = -1 → z = f y) ∧ ∀ hn : 0 ≤ n,
      Integrable (boundaryWeight B β n hn f y)
        (volume.comap (Subtype.val : Set.Iic y → ℝ)) ∧
      z = ∫ x : Set.Iic y, boundaryWeight B β n hn f y x
        ∂(volume.comap (Subtype.val : Set.Iic y → ℝ))} := by
  classical
  by_cases hbase : n = -1
  · refine ⟨f y, fun _ => rfl, ?_⟩
    intro hn
    omega
  · have hn : 0 ≤ n := by
      have := h.1
      omega
    refine ⟨∫ x : Set.Iic y, boundaryWeight B β n hn f y x
      ∂(volume.comap (Subtype.val : Set.Iic y → ℝ)), ?_, ?_⟩
    · intro heq
      exact (hbase heq).elim
    · intro hn'
      exact ⟨h.2 hn', rfl⟩

/-- The semi-discrete polymer profile normalized at zero for n ≥ 0 (KH-E52). -/
def IsNormalizedSdBoundary (β : PositiveTemperature) (B : BrownianRows)
    (n : ℤ) (f Z : C(ℝ, ℝ)) : Prop :=
  ∃ h : HasBoundaryPathIntegrals B β n f,
    0 < (boundaryPartition B β n f 0 (h 0)).1 ∧
      ∀ y : ℝ, Z y = (boundaryPartition B β n f y (h y)).1 /
        (boundaryPartition B β n f 0 (h 0)).1

end

end KPZHorizon.Horizon.Reading
