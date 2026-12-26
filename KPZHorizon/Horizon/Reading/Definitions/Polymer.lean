module

public import KPZHorizon.Horizon.Reading.Setting
public import KPZHorizon.Horizon.Reading.Definitions.Heights

/-! # Poisson transitions and the semi-discrete polymer

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
In the O’Connell–Yor polymer the level runs from m to n and time runs along a row.
The paper’s Poisson kernel q uses its zero extension. Lemma 3.5 uses the filtration of
forward increments from x, including when x is negative (KH-E37).
The errata keys refer to campaigns/kpz-horizon/ERRATA.md.

| Source | Lean |
| --- | --- |
| Lemma 3.4 | poissonSqProduct, poissonG |
| Lemma 3.5 | normalizedKernel, IsItoIntegral |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- Admissible level differences and durations are nonnegative. -/
def PoissonDomain (n : ℤ) (y : ℝ) : Prop :=
  0 ≤ n ∧ 0 ≤ y

/-- The Poisson transition probability q, extended by zero off the admissible region. -/
def poissonMass (n : ℤ) (y : ℝ) : ℝ := by
  classical
  exact if h : PoissonDomain n y then
    (ProbabilityTheory.poissonMeasure (⟨y, h.2⟩ : NNReal)).real {n.toNat}
  else 0

/-- Insert the initial and final coordinates before taking differences. -/
def withEndpoints {α : Type*} (k : ℕ) (x y : α) (v : Fin k → α) :
    Fin (k + 2) → α :=
  Fin.cons x (Fin.snoc v y)

/-- The time simplex requires strictly increasing coordinates including the endpoints. -/
def timeSimplex (k : ℕ) (x y : ℝ) : Set (Fin k → ℝ) :=
  {v | StrictMono (withEndpoints k x y v)}

/-- The level simplex permits repeated levels between m and n. -/
def levelSimplex (k : ℕ) (m n : ℤ) : Set (Fin k → ℤ) :=
  {v | Monotone (withEndpoints k m n v)}

/-- The time gap between consecutive simplex points with the endpoints included. -/
def gap (k : ℕ) (x y : ℝ) (v : timeSimplex k x y)
    (i : Fin (k + 1)) : ℝ :=
  withEndpoints k x y v.val i.succ - withEndpoints k x y v.val i.castSucc

/-- The product of squared transition probabilities on consecutive gaps. -/
def poissonSqProduct (k : ℕ) (m n : ℤ) (x y : ℝ)
    (nv : levelSimplex k m n) (yv : timeSimplex k x y) : ℝ :=
  ∏ i : Fin (k + 1),
    poissonMass
      (withEndpoints k m n nv.val i.succ -
        withEndpoints k m n nv.val i.castSucc)
      (gap k x y yv i) ^ 2

/-- The nonnegative number of levels crossed in the ith gap. -/
def levelGap (k : ℕ) (m n : ℤ) (v : levelSimplex k m n) (i : Fin (k + 1)) : ℕ :=
  (withEndpoints k m n v.val i.succ -
    withEndpoints k m n v.val i.castSucc).toNat

/-- The majorant g bounds the Poisson product even on repeated levels (KH-E38). -/
def poissonG (k : ℕ) (m n : ℤ) (x y : ℝ)
    (nv : levelSimplex k m n) (yv : timeSimplex k x y) : ℝ :=
  Real.exp (-2 * (y - x)) * (2 : ℝ) ^ (2 * (n - m).toNat) /
      Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
    ∏ i : Fin (k + 1),
      gap k x y yv i ^ (2 * levelGap k m n nv i) /
        (((2 * levelGap k m n nv i).factorial : ℝ) *
          Real.sqrt (max (levelGap k m n nv i) 1 : ℕ))

/-- Lebesgue measure on the open time simplex. -/
def simplexMeasure (k : ℕ) (x y : ℝ) : Measure (timeSimplex k x y) :=
  volume.comap (Subtype.val : timeSimplex k x y → (Fin k → ℝ))

/-- Lebesgue measure on [0,T] in nonnegative time, times the probability P. -/
def timeProbabilityMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (T : ℝ≥0) (P : Measure Ω) :
    Measure (ℝ≥0 × Ω) :=
  (Measure.map Real.toNNReal
    (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))).prod P

/-- An adapted Brownian vector has covariance rate a on the filtration ℱ. -/
structure IsBrownianVectorOn {Ω : Type*} {ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι]
    (ℱ : Filtration ℝ≥0 mΩ) (a : Matrix ι ι ℝ) (T : ℝ≥0)
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (P : Measure Ω) : Prop where
  /-- The ambient law is a probability. -/
  probability : IsProbabilityMeasure P
  /-- The covariance rate is positive semidefinite. -/
  posSemidef : a.PosSemidef
  /-- The process starts at zero. -/
  zero : ∀ᵐ ω ∂P, B ⟨0, T.2⟩ ω = 0
  /-- Observations use only current information. -/
  adapted : ∀ u : Set.Iic T, Measurable[ℱ u.1] (B u)
  /-- Almost all paths are continuous. -/
  continuous : ∀ᵐ ω ∂P,
    Continuous (fun u : Set.Iic T => B u ω)
  /-- The covariance of an increment scales with elapsed time. -/
  hasLaw_sub : ∀ s t : Set.Iic T, s ≤ t →
    HasLaw (fun ω => B t ω - B s ω)
      (multivariateGaussian 0
        (((t.1 : ℝ) - (s.1 : ℝ)) • a)) P
  /-- Future increments are independent of the past. -/
  indep_past : ∀ s t : Set.Iic T, s ≤ t →
    Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω)
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ ι)))
      (ℱ s.1) P

/-- Finite predictable steps with square-integrable left-endpoint coefficients. -/
structure PredictableElementary
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω) where
  /-- The number of time intervals. -/
  count : ℕ
  /-- Left endpoints. -/
  left : Fin count → Set.Iic T
  /-- Right endpoints. -/
  right : Fin count → Set.Iic T
  /-- Time increases across each interval. -/
  left_le_right : ∀ k, left k ≤ right k
  /-- Random coefficients of the steps. -/
  coeff : Fin count → Ω → ℝ
  /-- The coefficient is known at the left endpoint. -/
  measurable_coeff : ∀ k, Measurable[ℱ (left k).1] (coeff k)
  /-- Each coefficient is square integrable. -/
  memLp_coeff : ∀ k, MemLp (coeff k) 2 P

/-- The process represented by the predictable steps. -/
def PredictableElementary.process
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (H : PredictableElementary ℱ T P) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, if (H.left k).1 < u ∧ u ≤ (H.right k).1 then H.coeff k ω else 0

/-- The closed linear span of the predictable steps in space-time L². -/
def elementaryIntegralDomain
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω) :
    Submodule ℝ (Lp ℝ 2 (timeProbabilityMeasure T P)) :=
  (Submodule.span ℝ
    {f : Lp ℝ 2 (timeProbabilityMeasure T P) |
      ∃ H : PredictableElementary ℱ T P,
        ∀ᵐ z ∂timeProbabilityMeasure T P, f z = H.process z.1 z.2}).topologicalClosure

/-- The stopped Brownian step sum in the coordinate i. -/
def PredictableElementary.brownianSum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (H : PredictableElementary ℱ T P)
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (i : ι) (u : Set.Iic T) (ω : Ω) : ℝ :=
  ∑ k, H.coeff k ω * (B (min (H.right k) u) ω i - B (min (H.left k) u) ω i)

/-- The stochastic integral I is the continuous linear extension of Brownian step sums.
Equality on the dense elementary processes fixes the operator on its entire domain. -/
def IsItoIntegral {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω)
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι) (i : ι) (u : Set.Iic T)
    (I : elementaryIntegralDomain ℱ T P →L[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (H : PredictableElementary ℱ T P) (f : elementaryIntegralDomain ℱ T P),
    (∀ᵐ z ∂timeProbabilityMeasure T P, f.1 z = H.process z.1 z.2) →
    (I f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u

/-- The strictly positive polymer inverse temperature γ. -/
abbrev InverseTemperature : Type := ↥(Set.Ioi (0 : ℝ))

/-- A pair of integer levels m ≤ n, including the single-level case. -/
abbrev LevelInterval := {mn : ℤ × ℤ // mn.1 ≤ mn.2}

/-- A pair of real coordinates x ≤ y, allowing zero duration. -/
abbrev OrderedEndpoints := {xy : ℝ × ℝ // xy.1 ≤ xy.2}

/-- The closed region of ordered jump coordinates between x and y. -/
def simplex (d : ℕ) (x y : ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ => x) (fun _ => y) ∩ {w | Monotone w}

/-- The Boltzmann factor of a path through the Brownian rows. -/
def polymerWeight (B : BrownianRows) (β : InverseTemperature) (m : ℤ)
    (d : ℕ) (x y : ℝ) (w : Fin d → ℝ) : ℝ :=
  Real.exp (β.1 * ∑ i : Fin (d + 1),
    (B (m + (i.val : ℤ)) ((Fin.snoc w y : Fin (d + 1) → ℝ) i) -
      B (m + (i.val : ℤ)) ((Fin.cons x w : Fin (d + 1) → ℝ) i)))

/-- The partition function is paired with integrability on its ordered domain. -/
noncomputable def partitionFunction (B : BrownianRows) (β : InverseTemperature) (mn : LevelInterval)
    (xy : OrderedEndpoints) :
    {z : ℝ //
      IntegrableOn
        (polymerWeight B β mn.1.1 (mn.1.2 - mn.1.1).toNat xy.1.1 xy.1.2)
        (simplex (mn.1.2 - mn.1.1).toNat xy.1.1 xy.1.2) volume ∧
      z = ∫ w in simplex (mn.1.2 - mn.1.1).toNat xy.1.1 xy.1.2,
        polymerWeight B β mn.1.1 (mn.1.2 - mn.1.1).toNat xy.1.1 xy.1.2 w} :=
  ⟨_, by
    let m := mn.1.1
    let d := (mn.1.2 - mn.1.1).toNat
    let x := xy.1.1
    let y := xy.1.2
    have hw : Continuous (polymerWeight B β m d x y) := by
      unfold polymerWeight
      refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ ?_))
      intro i _
      have hl : Continuous (fun w : Fin d → ℝ => (Fin.cons x w : Fin (d + 1) → ℝ)) := by
        fun_prop
      have hr : Continuous (fun w : Fin d → ℝ => (Fin.snoc w y : Fin (d + 1) → ℝ)) := by
        fun_prop
      exact ((B (m + (i.val : ℤ))).continuous.comp ((continuous_apply i).comp hr)).sub
        ((B (m + (i.val : ℤ))).continuous.comp ((continuous_apply i).comp hl))
    exact hw.continuousOn.integrableOn_compact (isCompact_Icc.inter_right isClosed_monotone), rfl⟩

/-- The normalized kernel Y removes the deterministic exponential prefactor. -/
def normalizedKernel (B : BrownianRows) (γ : InverseTemperature)
    (mn : LevelInterval) (xy : OrderedEndpoints) : ℝ :=
  Real.exp (-(xy.1.2 - xy.1.1) - γ.1 ^ 2 / 2 * (xy.1.2 - xy.1.1)) *
    (partitionFunction B γ mn xy).1

/-- The rows between the two levels of the polymer, including both endpoints. -/
def sdRows {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ)) (mn : LevelInterval)
    (j : Set.Icc mn.1.1 mn.1.2) : Ω → C(ℝ, ℝ) :=
  B j.1

/-- The solution Y on row j at elapsed time u from the initial point x. -/
def forwardKernel {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (γ : InverseTemperature) (mn : LevelInterval)
    (j : Set.Icc mn.1.1 mn.1.2) (x : ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  normalizedKernel (fun r => B r ω) γ ⟨(mn.1.1, j.1), j.2.1⟩
    ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩

/-- The transition probability from j to n in the elapsed time t − s. -/
def sdPoissonKernel (n j : ℤ) (t s : ℝ) : ℝ :=
  poissonMass (n - j) (t - s)

/-- The forward Brownian vector consists of increments based at x (KH-E37). -/
def forwardBrownianVector
    {Ω ι : Type*} (B : ι → Ω → C(ℝ, ℝ)) (x : ℝ)
    (u : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => reanchorPath x (B i ω) (u : ℝ))

/-- The natural filtration of the forward Brownian vector. -/
def forwardBrownianFiltration
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    (B : ι → Ω → C(ℝ, ℝ)) (x : ℝ)
    (hBmeas : ∀ i, Measurable (B i)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (forwardBrownianVector B x) (fun u => by
    apply Measurable.stronglyMeasurable
    exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp
      (Measurable.of_eval fun i =>
        ((ContinuousMap.measurable_eval ((u : ℝ) + x)).comp (hBmeas i)).sub
          ((ContinuousMap.measurable_eval x).comp (hBmeas i))))

/-- The deterministic kernel times the current solution inside the restart interval. -/
def deterministicKernelInput
    {Ω : Type*} {T : ℝ≥0} (K : ℝ → ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ)
    (a t : Set.Iic T) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if a.1 < s ∧ s ≤ t.1 then K (t.1 : ℝ) (s : ℝ) * H s ω else 0

end

end KPZHorizon.Horizon.Reading
