module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Order.Directed
public import Mathlib.Data.List.Chain
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Dynamics.Ergodic.Extreme

/-! # Dynkin’s probability classes and sufficient statistics

E. B. Dynkin, *Sufficient statistics and extreme points* (1978).
The probability classes have the trace of the evaluation σ-field. ℕ starts at zero.
Mₑ(M) displays the class M in Dynkin’s subscript notation. G(Π) denotes the Gibbs states.
DY references use campaigns/dynkin-extremes/ERRATA.md and Q2 uses the scope ruling.

| Dynkin | Lean |
| --- | --- |
| §2 | IsBarycentre, IsExtremePoint, IsSimplex |
| §3 | IsHSufficient, IsHSufficientStatistic |
| §4 | IsBSpace, IsAsymptoticallyHSufficient |
| §5 | Specification, Specification.gibbsStates |
| §6 | shiftCesaroKernels |
| §9 | markovLaws, IsSplicingKernel |
| §12 | stationaryMarkovLaws, realTimeStationaryMarkovLaws, continuousStationaryMarkovLaws |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory NNReal

namespace ExtremeDecomposition.Dynkin.Reading

/-! ## §2. Probability mixtures -/

/-- §2.3: P is the barycentre of μ when each event probability is its μ-average. -/
def IsBarycentre {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (μ : ProbabilityMeasure M)
    (P : ProbabilityMeasure Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet A →
    Measurable (fun R : M => (R.val : Measure Ω) A) ∧
      (P : Measure Ω) A = ∫⁻ R : M, (R.val : Measure Ω) A ∂(μ : Measure M)

/-- §2.1: P is extreme if only the point mass at P represents it. -/
def IsExtremePoint {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (P : ProbabilityMeasure Ω) : Prop :=
  ∃ hP : P ∈ M, ∀ μ : ProbabilityMeasure M, IsBarycentre M μ P →
    (μ : Measure M) = Measure.dirac (⟨P, hP⟩ : M)

/-- §2.1: Mₑ is the set of extreme points of M. -/
def extremePoints {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) : Set (ProbabilityMeasure Ω) :=
  {P | IsExtremePoint M P}

scoped notation "Mₑ(" M ")" => extremePoints M

/-- §2.1: μ is concentrated on S when μ-almost every point belongs to S. -/
def IsConcentratedOn {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (S : Set X) : Prop :=
  ∀ᵐ x ∂(μ : Measure X), x ∈ S

/-- §2.1: M is convex when it contains all probability barycentres. -/
def IsConvexClass {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) : Prop :=
  ∀ μ : ProbabilityMeasure M, ∃ P : M, IsBarycentre M μ P.val

/-- §2.1: a simplex M has measurable extremes and unique representations there. -/
def IsSimplex {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) : Prop :=
  IsConvexClass M ∧ MeasurableSet {P : M | P.val ∈ Mₑ(M)} ∧
    ∀ P : M, ∃! μ : ProbabilityMeasure M,
      IsBarycentre M μ P.val ∧ IsConcentratedOn μ {R : M | R.val ∈ Mₑ(M)}

/-- §2.1: T is measurable and takes barycentres to barycentres. -/
def PreservesConvexStructure {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (M : Set (ProbabilityMeasure Ω)) (N : Set (ProbabilityMeasure Ξ)) (T : M → N) : Prop :=
  Measurable T ∧ ∀ (μ : ProbabilityMeasure M) (P : M), IsBarycentre M μ P.val →
    IsBarycentre N (μ.map T) (T P).val

/-- §2.1: a convex measurable isomorphism preserves mixtures in both directions. -/
def IsConvexMeasurableIsomorphism {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (M : Set (ProbabilityMeasure Ω)) (N : Set (ProbabilityMeasure Ξ)) (T : M ≃ N) : Prop :=
  PreservesConvexStructure M N T ∧ PreservesConvexStructure N M T.symm

/-! ## §3. Sufficiency -/

/-- §3.1: M is separable if countably many measurable events distinguish its members. -/
def IsSeparableClass {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) : Prop :=
  ∃ 𝒜 : Set (Set Ω), 𝒜.Countable ∧ (∀ A ∈ 𝒜, MeasurableSet[m] A) ∧
    ∀ P ∈ M, ∀ R ∈ M, (∀ A ∈ 𝒜, (P : Measure Ω) A = (R : Measure Ω) A) → P = R

/-- §3.3: Q is a kernel on Ω bundled with Mathlib's Markov property for its rows. -/
abbrev MarkovKernel (Ω : Type*) [m : MeasurableSpace Ω] :=
  {Q : ProbabilityTheory.Kernel Ω Ω // ProbabilityTheory.IsMarkovKernel Q}

/-- §3.1: Q(ω,·) is the probability at the given sample point. -/
def kernelRow {Ω : Type*} [m : MeasurableSpace Ω] (Q : MarkovKernel Ω)
    (ω : Ω) : ProbabilityMeasure Ω :=
  ⟨Q.val ω, Q.property.isProbabilityMeasure ω⟩

/-- §3.1 (3.1): Q gives common conditional probabilities given F₀. -/
def IsCommonConditionalKernel {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (m₀ : MeasurableSpace Ω)
    (Q : MarkovKernel (m := m) Ω) : Prop :=
  m₀ ≤ m ∧ ∀ P ∈ M, ∀ A : Set Ω, MeasurableSet[m] A →
    Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) (P : Measure[m] Ω) ∧
      (P : Measure[m] Ω)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] =ᵐ[(P : Measure[m] Ω)]
        fun ω => (Q.val ω A).toReal

/-- §3.1 (3.2): Q(ω,·) lies in M almost surely under each P in M. -/
def HasRowsInClass {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Q : MarkovKernel Ω) : Prop :=
  ∀ P ∈ M, ∀ᵐ ω ∂(P : Measure Ω), kernelRow Q ω ∈ M

/-- §3.1: F₀ is H-sufficient for M by (3.1) and (3.2) with the same Q. -/
def IsHSufficient {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (m₀ : MeasurableSpace Ω) : Prop :=
  ∃ Q : MarkovKernel (m := m) Ω,
    IsCommonConditionalKernel (m := m) M m₀ Q ∧ HasRowsInClass (m := m) M Q

/-- §3.1 (3.3): μ is the law of the random row Q(ω,·) under P on the trace space M. -/
def IsKernelLaw {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Q : MarkovKernel Ω)
    (P : ProbabilityMeasure Ω) (μ : ProbabilityMeasure M) : Prop :=
  ∀ Γ : Set M, MeasurableSet Γ →
    NullMeasurableSet {ω : Ω | ∃ R : M, R ∈ Γ ∧ kernelRow Q ω = R.val} (P : Measure Ω) ∧
      (μ : Measure M) Γ =
        (P : Measure Ω) {ω : Ω | ∃ R : M, R ∈ Γ ∧ kernelRow Q ω = R.val}

/-- §3.1: P is trivial on F₀ if every event there has probability zero or one. -/
def IsTrivialOn {Ω : Type*} [m : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (m₀ : MeasurableSpace Ω) : Prop :=
  m₀ ≤ m ∧ ∀ A : Set Ω, MeasurableSet[m₀] A →
    (P : Measure[m] Ω) A = 0 ∨ (P : Measure[m] Ω) A = 1

/-- §3.3: f is bounded and measurable for the field m. -/
def IsBoundedMeasurable {Ω : Type*} (m : MeasurableSpace Ω) (f : Ω → ℝ) : Prop :=
  Measurable[m] f ∧ ∃ C : ℝ, ∀ ω : Ω, |f ω| ≤ C

/-- §3.3: Qf integrates f against each row of Q, as in (3.16). -/
def KernelActsOnFunction {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : MarkovKernel Ω) (f Qf : Ω → ℝ) : Prop :=
  ∀ ω : Ω, Integrable f (Q.val ω) ∧ Qf ω = ∫ ω', f ω' ∂(Q.val ω)

/-- §3.3 (3.17): PQ acts on events by averaging Q against P. -/
def KernelActsOnMeasure {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : MarkovKernel Ω) (P PQ : ProbabilityMeasure Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet[m] A → Measurable (fun ω => Q.val ω A) ∧
    (PQ : Measure Ω) A = ∫⁻ ω, Q.val ω A ∂(P : Measure Ω)

/-- §6.1: the probability P is invariant, PQ = P. -/
def IsInvariantMeasure {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : MarkovKernel Ω) (P : ProbabilityMeasure Ω) : Prop :=
  KernelActsOnMeasure Q P P

/-- §6.1: M consists of the laws fixed by the shift kernel. -/
def invariantMeasures {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : MarkovKernel Ω) : Set (ProbabilityMeasure Ω) :=
  {P | IsInvariantMeasure Q P}

/-- For every bounded measurable f, the same Qf is a conditional mean of f given F₀
under each P in M (§3.3, equation (3.20)). -/
def IsSufficientStatisticFor {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (m₀ : MeasurableSpace Ω)
    (Q : MarkovKernel (m := m) Ω) : Prop :=
  m₀ ≤ m ∧ ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
    ∃ Qf : Ω → ℝ, KernelActsOnFunction (m := m) Q f Qf ∧
      ∀ P ∈ M, Integrable f (P : Measure[m] Ω) ∧
        (P : Measure[m] Ω)[f | m₀] =ᵐ[(P : Measure[m] Ω)] Qf

/-- §3.3: Q is a sufficient statistic for M relative to some field. -/
def IsSufficientStatistic {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Q : MarkovKernel Ω) : Prop :=
  ∃ m₀ : MeasurableSpace Ω, IsSufficientStatisticFor (m := m) M m₀ Q

/-- §3.3: Q is an H-sufficient statistic if it is sufficient with rows in M a.s. -/
def IsHSufficientStatistic {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Q : MarkovKernel Ω) : Prop :=
  IsSufficientStatistic M Q ∧ HasRowsInClass M Q

/-! ## §4. B-spaces and limits -/

/-- §4.2.B: fₙ tends to g pointwise under a single uniform bound. -/
def TendstoBoundedly {Ω : Type*} (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  (∀ ω : Ω, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) ∧
    ∃ C : ℝ, ∀ (n : ℕ) (ω : Ω), |f n ω| ≤ C

/-- §4.2.A: limits of the integrals on W are realized by a probability ν. -/
def HasSupportLimitProperty {Ω : Type*} [m : MeasurableSpace Ω]
    (W : Set (Ω → ℝ)) : Prop :=
  ∀ (μ : ℕ → ProbabilityMeasure Ω) (l : (Ω → ℝ) → ℝ),
    (∀ f ∈ W, (∀ n : ℕ, Integrable f (μ n : Measure Ω)) ∧
      Tendsto (fun n => ∫ ω, f ω ∂(μ n : Measure Ω)) atTop (𝓝 (l f))) →
    ∃ ν : ProbabilityMeasure Ω, ∀ f ∈ W,
      Integrable f (ν : Measure Ω) ∧ l f = ∫ ω, f ω ∂(ν : Measure Ω)

/-- §4.2.B: closing W under linear operations and bounded limits gives all bounded tests. -/
def HasSupportClosureProperty {Ω : Type*} (m : MeasurableSpace Ω)
    (W : Set (Ω → ℝ)) : Prop :=
  ∀ H : Set (Ω → ℝ), W ⊆ H →
    (∀ f ∈ H, ∀ g ∈ H, (fun ω => f ω + g ω) ∈ H) →
    (∀ (c : ℝ) (f : Ω → ℝ), f ∈ H → (fun ω => c * f ω) ∈ H) →
    (∀ (f : ℕ → Ω → ℝ) (g : Ω → ℝ),
      (∀ n : ℕ, f n ∈ H) → TendstoBoundedly f g → g ∈ H) →
    ∀ f : Ω → ℝ, IsBoundedMeasurable m f → f ∈ H

/-- §4.2: a support system W is countable and satisfies A and B. -/
def IsSupportSystem {Ω : Type*} [m : MeasurableSpace Ω] (W : Set (Ω → ℝ)) : Prop :=
  W.Countable ∧ (∀ f ∈ W, IsBoundedMeasurable m f) ∧
    HasSupportLimitProperty W ∧ HasSupportClosureProperty m W

/-- §4.2: a B-space admits a support system W. -/
def IsBSpace (Ω : Type*) [m : MeasurableSpace Ω] : Prop :=
  ∃ W : Set (Ω → ℝ), IsSupportSystem W

/-- §4.1 (4.1): Qₙ f tends to Qf almost surely for each law and bounded measurable f. -/
def TendstoKernelMAE {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Qn : ℕ → MarkovKernel Ω)
    (Q : MarkovKernel Ω) : Prop :=
  ∀ P ∈ M, ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
    ∃ (Qnf : ℕ → Ω → ℝ) (Qf : Ω → ℝ),
      (∀ n : ℕ, KernelActsOnFunction (Qn n) f (Qnf n)) ∧
      KernelActsOnFunction Q f Qf ∧
      ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun n => Qnf n ω) atTop (𝓝 (Qf ω))

/-- §4.1: Qₙ converges M-a.s. on bounded tests to an H-sufficient statistic. -/
def IsAsymptoticallyHSufficient {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Qn : ℕ → MarkovKernel Ω) : Prop :=
  ∃ Q : MarkovKernel Ω, IsHSufficientStatistic M Q ∧ TendstoKernelMAE M Qn Q

/-! ## §5. Specifications -/

/-- §5.1: some Λₙ dominates each given index (DY-E34). -/
def IsCofinalSequence {L : Type*} [Preorder L] (Λn : ℕ → L) : Prop :=
  ∀ Λ : L, ∃ n : ℕ, Λ ≤ Λn n

/-- §5.1: a specification Π has decreasing fields and consistent kernels (DY-E34). -/
structure Specification (L Ω : Type*) [PartialOrder L] [m : MeasurableSpace Ω] where
  /-- Directedness of L. -/
  directed : IsDirected L (· ≤ ·)
  /-- Local fields F_Λ. -/
  field : L → MeasurableSpace Ω
  /-- Each field lies in the ambient field. -/
  field_le : ∀ Λ : L, field Λ ≤ m
  /-- Conditional kernels Π_Λ. -/
  kernel : L → MarkovKernel Ω
  /-- The fields decrease (A). -/
  decreasing : ∀ Λ Λ' : L, Λ ≤ Λ' → field Λ' ≤ field Λ
  /-- Larger indices absorb smaller ones (B). -/
  absorption : ∀ Λ Λ' : L, Λ ≤ Λ' →
    (kernel Λ).val ∘ₖ (kernel Λ').val = (kernel Λ').val
  /-- Π_Λ maps bounded tests into F_Λ (C). -/
  output_measurable : ∀ (Λ : L) (f : Ω → ℝ), IsBoundedMeasurable m f →
    ∃ Pf : Ω → ℝ, KernelActsOnFunction (kernel Λ) f Pf ∧
      IsBoundedMeasurable (field Λ) Pf
  /-- Π_Λ fixes F_Λ-measurable tests (D). -/
  identity_on_field : ∀ (Λ : L) (f : Ω → ℝ), IsBoundedMeasurable (field Λ) f →
    KernelActsOnFunction (kernel Λ) f f

/-- §5.1 (5.1): Π gives the conditionals of P given each local field (DY-E05). -/
def IsGibbsState {L Ω : Type*} [PartialOrder L] [m : MeasurableSpace Ω]
    (spec : Specification L Ω) (P : ProbabilityMeasure Ω) : Prop :=
  ∀ f : Ω → ℝ, IsBoundedMeasurable m f → ∀ Λ : L,
    ∃ Pf : Ω → ℝ, KernelActsOnFunction (spec.kernel Λ) f Pf ∧
      Integrable f (P : Measure Ω) ∧
      (P : Measure Ω)[f | spec.field Λ] =ᵐ[(P : Measure Ω)] Pf

/-- §5.1: G(Π) consists of the Gibbs states for Π. -/
def Specification.gibbsStates {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω]
    (spec : Specification L Ω) : Set (ProbabilityMeasure Ω) :=
  {P | IsGibbsState spec P}

scoped notation "G(" spec ")" => Specification.gibbsStates spec

/-- §5.2: the tail F₀ is the intersection of the fields of Π. -/
abbrev Specification.tailField {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω]
    (spec : Specification L Ω) : MeasurableSpace Ω :=
  ⨅ Λ : L, spec.field Λ

/-! ## §6. Shifts -/

/-- §6.1: the shift T acts by the deterministic kernel δ at Tω. -/
noncomputable def shiftKernel {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) : MarkovKernel Ω :=
  ⟨Kernel.deterministic T hT, inferInstance⟩

/-- §6.1 (6.1): Qₙ averages the first n iterates, starting with the identity. -/
noncomputable def shiftCesaroKernel {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (n : ℕ+) : MarkovKernel Ω := by
  refine ⟨⟨fun ω => (n.val : ℝ≥0∞)⁻¹ •
    ∑ k ∈ Finset.range n.val, (shiftKernel (T^[k]) (hT.iterate k)).val ω, ?_⟩, ⟨?_⟩⟩
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    exact (Finset.measurable_fun_sum _ fun k _ =>
      (shiftKernel (T^[k]) (hT.iterate k)).val.measurable_coe hA).const_mul _
  · intro ω
    constructor
    change ((n.val : ℝ≥0∞)⁻¹ •
      ∑ k ∈ Finset.range n.val, (shiftKernel (T^[k]) (hT.iterate k)).val ω) Set.univ = 1
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      shiftKernel, Kernel.deterministic_apply, measure_univ, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast n.ne_zero) (ENNReal.natCast_ne_top _)

/-- §6.1: the sequence Qₙ of (6.1), indexed here by n starting at length n + 1. -/
noncomputable def shiftCesaroKernels {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) : ℕ → MarkovKernel Ω :=
  fun n => shiftCesaroKernel T hT ⟨n + 1, Nat.succ_pos n⟩

/-! ## §9. Markov laws -/

/-- §9.1: E_S is the product of state spaces with its coordinate σ-field. -/
abbrev ProcessPath {S : Type*} (E : S → Type*) := (s : S) → E s

/-- §9.1: Xₛ evaluates the path at s. -/
def processCoordinate {S : Type*} {E : S → Type*} (s : S) (ω : ProcessPath E) : E s := ω s

/-- §8.1: F_I is generated by the coordinates indexed by I. -/
abbrev coordinateField {S : Type*} (E : S → Type*) [∀ s, MeasurableSpace (E s)]
    (I : Set S) : MeasurableSpace (ProcessPath E) :=
  ⨆ s : I, MeasurableSpace.comap (processCoordinate s.val) inferInstance

/-- §9.1: F≤ₛ records the past including time s. -/
abbrev pastLE {S : Type*} [LinearOrder S] (E : S → Type*)
    [∀ s, MeasurableSpace (E s)] (s : S) := coordinateField E (Set.Iic s)

/-- §9.1: F<ₛ records the strict past of s. -/
abbrev pastLT {S : Type*} [LinearOrder S] (E : S → Type*)
    [∀ s, MeasurableSpace (E s)] (s : S) := coordinateField E (Set.Iio s)

/-- §9.2: F₀ is the intersection of the strict past fields. -/
abbrev markovTailField {S : Type*} [LinearOrder S] (E : S → Type*)
    [∀ s, MeasurableSpace (E s)] := ⨅ s : S, pastLT E s

/-- §9.1: the kernels p(s,x;t,·) have strictly ordered time arguments. -/
abbrev TransitionKernels {S : Type*} [LinearOrder S] (E : S → Type*)
    [∀ s, MeasurableSpace (E s)] := ∀ s t : S, s < t → Kernel (E s) (E t)

/-- §9.1 (9.1): p is Markov and satisfies the Chapman–Kolmogorov equations. -/
def IsMarkovTransitionFunction {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E) : Prop :=
  (∀ s t (h : s < t), IsMarkovKernel (p s t h)) ∧
    ∀ s t u (hst : s < t) (htu : t < u),
      p s u (hst.trans htu) = p t u htu ∘ₖ p s t hst

/-- §9.1: the future E_Λₛ carries coordinates strictly after s. -/
abbrev FuturePath {S : Type*} [LinearOrder S] (E : S → Type*) (s : S) :=
  (t : Set.Ioi s) → E t.val

/-- §9.1 (9.2): the kernel multiplies transitions restricted to cylinder events. -/
noncomputable def cylinderKernel {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E)
    (A : ∀ t, Set (E t)) (hA : ∀ t, MeasurableSet (A t)) :
    (s : S) → (ts : List S) → (s :: ts).IsChain (· < ·) → Kernel (E s) (PUnit : Type)
  | s, [], _ => Kernel.discard (E s)
  | s, t :: ts, h => cylinderKernel p A hA t ts h.tail ∘ₖ (p s t h.rel).restrict (hA t)

/-- §9.1 (9.2): Q has the finite-dimensional laws from x at s (DY-E29). -/
def IsFutureLaw {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E) (s : S) (x : E s)
    (Q : ProbabilityMeasure (FuturePath E s)) : Prop :=
  ∀ (ts : List S) (ht : (s :: ts).IsChain (· < ·))
    (A : ∀ t, Set (E t)) (hA : ∀ t, MeasurableSet (A t)),
    (Q : Measure (FuturePath E s)) {y | ∀ t : Set.Ioi s, t.val ∈ ts → y t ∈ A t.val} =
      cylinderKernel p A hA s ts ht x Set.univ

/-- §9.1 (9.3): retain ω through s and append y after s. -/
def spliceFuture {S : Type*} [LinearOrder S] {E : S → Type*} (s : S)
    (ω : ProcessPath E) (y : FuturePath E s) : ProcessPath E :=
  fun t => if h : s < t then y ⟨t, h⟩ else ω t

/-- §9.1: the projection to E_Λₛ forgets coordinates through s. -/
def restrictFuture {S : Type*} [LinearOrder S] {E : S → Type*}
    (s : S) (ω : ProcessPath E) : FuturePath E s := fun t => ω t.val

/-- §9.1 (9.3): Πₛ keeps the past and samples a future starting at Xₛ. -/
def IsSplicingKernel {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E) (s : S)
    (pi : MarkovKernel (ProcessPath E)) : Prop :=
  ∀ ω : ProcessPath E, ∃ Q : ProbabilityMeasure (FuturePath E s),
    IsFutureLaw p s (ω s) Q ∧ pi.val ω = (Q : Measure (FuturePath E s)).map (spliceFuture s ω)

/-- §9.1 (9.4): M(p) consists of laws with the prescribed conditional future. -/
def markovLaws {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E) :
    Set (ProbabilityMeasure (ProcessPath E)) :=
  {P | ∀ s : S, ∃ Q : E s → ProbabilityMeasure (FuturePath E s),
    (∀ x, IsFutureLaw p s x (Q x)) ∧
    ∀ A : Set (FuturePath E s), MeasurableSet A →
      Integrable ((restrictFuture s ⁻¹' A).indicator (fun _ => (1 : ℝ))) (P : Measure _) ∧
      (P : Measure _)[(restrictFuture s ⁻¹' A).indicator (fun _ => (1 : ℝ)) | pastLE E s]
        =ᵐ[(P : Measure _)] fun ω => ((Q (ω s) : Measure _) A).toReal}

/-! ## §12. Integer time -/

/-- §12.1: p(t − s) is the corresponding power of the one-step kernel. -/
noncomputable def discreteTransitions {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) : TransitionKernels (fun _ : ℤ => E) :=
  fun s t _hst => p.val ^ (t - s).toNat

/-- §12.1: θₖ translates integer time by k. -/
def integerShift {E : Type*} (k : ℤ) (ω : ℤ → E) : ℤ → E := fun s => ω (s + k)

/-- §12.1: F₀ is the intersection of the past fields on integer paths. -/
abbrev stationaryTailField (E : Type*) [MeasurableSpace E] : MeasurableSpace (ℤ → E) :=
  ⨅ s : ℤ, pastLE (fun _ : ℤ => E) s

/-- §12.1: F₀ invariant under the unit shift, hence under all integer shifts. -/
abbrev stationaryInvariantTailField (E : Type*) [MeasurableSpace E] :
    MeasurableSpace (ℤ → E) :=
  MeasurableSpace.invariants (m := stationaryTailField E) (integerShift 1)

/-- §12.1: Mθ(p) consists of stationary Markov laws on two-sided integer paths. -/
def stationaryMarkovLaws {E : Type*} [MeasurableSpace E] (p : MarkovKernel E) :
    Set (ProbabilityMeasure (ℤ → E)) :=
  {P | P ∈ markovLaws (discreteTransitions p) ∧
    ∀ k : ℤ, MeasurePreserving (integerShift k) (P : Measure (ℤ → E)) (P : Measure (ℤ → E))}

/-- §12.2: N consists of the distributions invariant under one step. -/
def stationaryDistributions {E : Type*} [MeasurableSpace E] (p : MarkovKernel E) :
    Set (ProbabilityMeasure E) := {ν | IsInvariantMeasure p ν}

/-- §12.2: P is stationary Markov with distribution ν at each integer time. -/
def IsStationaryMarkovLaw {E : Type*} [MeasurableSpace E] (p : MarkovKernel E)
    (ν : ProbabilityMeasure E) (P : ProbabilityMeasure (ℤ → E)) : Prop :=
  P ∈ stationaryMarkovLaws p ∧ ∀ t : ℤ, P.map (processCoordinate t) = ν

/-! ## §12. Real time -/

/-- §12.1: the Markov semigroup V acts jointly measurably on bounded tests (DY-E32). -/
def IsMeasurableMarkovSemigroup {Ω : Type*} [m : MeasurableSpace Ω]
    (V : ℝ≥0 → MarkovKernel Ω) : Prop :=
  (∀ s t : ℝ≥0,
    (V (s + t)).val = (V t).val ∘ₖ (V s).val) ∧
  ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
    ∃ Vf : ℝ≥0 → Ω → ℝ,
      (∀ t, KernelActsOnFunction (V t) f (Vf t)) ∧
      Measurable (fun p : ℝ≥0 × Ω => Vf p.1 p.2)

/-- §3.4: M consists of the laws invariant under every member of V. -/
def familyInvariantMeasures {Ω T : Type*} [m : MeasurableSpace Ω]
    (V : T → MarkovKernel Ω) : Set (ProbabilityMeasure Ω) :=
  {P | ∀ t : T, IsInvariantMeasure (V t) P}

/-- §12.2: N requires invariance at every time including zero (DY-E30, DY-E32). -/
abbrev realTimeStationaryDistributions {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) := familyInvariantMeasures p

/-- §12.1: the transition from s to t uses p(t − s) for s < t (DY-E30). -/
def realTimeTransitions {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) : TransitionKernels (fun _ : ℝ => E) :=
  fun s t h => (p ⟨t - s, (sub_pos.mpr h).le⟩).val

/-- §12.1: θₜ translates the time argument of a real path by t. -/
def realTimeShift {E : Type*} (t : ℝ) (ω : ProcessPath (fun _ : ℝ => E)) :
    ProcessPath (fun _ : ℝ => E) := fun s => ω (s + t)

/-- §12.1: M(p) consists of Markov laws at real times. -/
abbrev realTimeMarkovLaws {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) := markovLaws (realTimeTransitions p)

/-- §12.1: Mθ(p) consists of stationary Markov laws on the full product. -/
def realTimeStationaryMarkovLaws {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) :
    Set (ProbabilityMeasure (ProcessPath (fun _ : ℝ => E))) :=
  {P | P ∈ realTimeMarkovLaws p ∧
    ∀ t : ℝ, MeasurePreserving (realTimeShift t) (P : Measure (ℝ → E)) (P : Measure (ℝ → E))}

/-- §12.2: P is stationary Markov with distribution ν at each real time. -/
def IsRealTimeStationaryMarkovLaw {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (ν : ProbabilityMeasure E)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E))) : Prop :=
  P ∈ realTimeStationaryMarkovLaws p ∧ ∀ t : ℝ, P.map (processCoordinate t) = ν

/-- §12.1: F₀ is the intersection of the real past fields. -/
noncomputable abbrev realTimeTailField (E : Type*) [MeasurableSpace E] :
    MeasurableSpace (ProcessPath (fun _ : ℝ => E)) :=
  ⨅ s : ℝ, pastLE (fun _ : ℝ => E) s

/-- §12.1 (DY-A2): shift invariance holds separately for each law and shift. -/
abbrev realTimeAEInvariantField {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) :
    MeasurableSpace (ProcessPath (fun _ : ℝ => E)) where
  MeasurableSet' A := MeasurableSet A ∧ ∀ P ∈ realTimeStationaryMarkovLaws p,
    ∀ t : ℝ, ∀ᵐ ω ∂(P : Measure _), ω ∈ A ↔ realTimeShift t ω ∈ A
  measurableSet_empty := ⟨MeasurableSet.empty, by intros; simp⟩
  measurableSet_compl := by
    intro A hA
    refine ⟨hA.1.compl, ?_⟩
    intro P hP t
    filter_upwards [hA.2 P hP t] with ω hω
    exact not_congr hω
  measurableSet_iUnion := by
    intro A hA
    refine ⟨MeasurableSet.iUnion (fun n => (hA n).1), ?_⟩
    intro P hP t
    have hall : ∀ᵐ ω ∂(P : Measure _),
        ∀ n : ℕ, ω ∈ A n ↔ realTimeShift t ω ∈ A n :=
      ae_all_iff.mpr (fun n => (hA n).2 P hP t)
    filter_upwards [hall] with ω hω
    simpa only [Set.mem_iUnion] using (exists_congr hω)

/-- §12.1 (DY-A2): F₀ restricted to events invariant a.s. under every stationary law. -/
noncomputable abbrev realTimeInvariantTailField {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) : MeasurableSpace (ProcessPath (fun _ : ℝ => E)) :=
  realTimeTailField E ⊓ realTimeAEInvariantField p

/-- §12.1 (DY-A2): A agrees with its translate a.s. for each t under P. -/
def IsAEInvariantRealFlowEvent {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ → Ω → Ω)
    (P : ProbabilityMeasure Ω) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ ∀ t : ℝ, ∀ᵐ ω ∂(P : Measure Ω), ω ∈ A ↔ θ t ω ∈ A

/-- §12.2 (DY-A2): the flow preserves P and its a.s. invariant events are trivial. -/
def IsErgodicRealFlow {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ → Ω → Ω)
    (P : ProbabilityMeasure Ω) : Prop :=
  (∀ t : ℝ, MeasurePreserving (θ t) (P : Measure Ω) (P : Measure Ω)) ∧
    ∀ A : Set Ω, MeasurableSet A →
      (∀ t : ℝ, ∀ᵐ ω ∂(P : Measure Ω), ω ∈ A ↔ θ t ω ∈ A) →
        (P : Measure Ω) A = 0 ∨ (P : Measure Ω) A = 1

/-! ## Rational and continuous paths -/

/-- §12.2 (Q2): restrict p to positive rational increments. -/
def rationalTimeTransitions {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) : TransitionKernels (fun _ : ℚ => E) :=
  fun s t h => (p ⟨(t : ℝ) - (s : ℝ),
    (sub_pos.mpr (Rat.cast_lt.mpr h)).le⟩).val

/-- §12.2 (Q2): θ_q translates the rational skeleton by q. -/
def rationalTimeShift {E : Type*} (q : ℚ) (ω : ProcessPath (fun _ : ℚ => E)) :
    ProcessPath (fun _ : ℚ => E) := fun s => ω (s + q)

/-- §12.2 (Q2): stationary Markov laws for the rational skeleton of p. -/
def rationalTimeStationaryMarkovLaws {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) :
    Set (ProbabilityMeasure (ProcessPath (fun _ : ℚ => E))) :=
  {P | P ∈ markovLaws (rationalTimeTransitions p) ∧
    ∀ q : ℚ, MeasurePreserving (rationalTimeShift q) (P : Measure (ℚ → E)) (P : Measure (ℚ → E))}

/-- §12.2 (Q2): the rational skeleton restricts the path to rational times. -/
def rationalSkeleton {E : Type*} (ω : ProcessPath (fun _ : ℝ => E)) :
    ProcessPath (fun _ : ℚ => E) := fun q => ω (q : ℝ)

/-- §12.2 (Q2): the path space C(ℝ,E) carries the compact-open topology. -/
abbrev ContinuousMarkovPath (E : Type*) [TopologicalSpace E] := C(ℝ, E)

/-- §12.2 (Q2): view a continuous path as a point of the product E^ℝ. -/
def continuousPathToProduct {E : Type*} [TopologicalSpace E]
    (ω : ContinuousMarkovPath E) : ProcessPath (fun _ : ℝ => E) := fun t => ω t

/-- §12.2 (Q2): θₜ translates continuous paths by t. -/
def continuousPathShift {E : Type*} [TopologicalSpace E] (t : ℝ)
    (ω : ContinuousMarkovPath E) : ContinuousMarkovPath E :=
  ⟨fun s => ω (s + t), ω.continuous.comp (continuous_id.add continuous_const)⟩

/-- §12.2 (Q2): stationary laws on continuous paths with Markov coordinate law. -/
def continuousStationaryMarkovLaws {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) : Set (ProbabilityMeasure (ContinuousMarkovPath E)) :=
  {P | P.map continuousPathToProduct ∈ realTimeMarkovLaws p ∧
    ∀ t : ℝ, MeasurePreserving (continuousPathShift t)
      (P : Measure (ContinuousMarkovPath E)) (P : Measure (ContinuousMarkovPath E))}

/-- §12.2 (Q2): P realizes the stationary distribution ν on continuous paths. -/
def IsContinuousStationaryMarkovLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (ν : ProbabilityMeasure E)
    (P : ProbabilityMeasure (ContinuousMarkovPath E)) : Prop :=
  P ∈ continuousStationaryMarkovLaws p ∧ ∀ t : ℝ, P.map (fun ω => ω t) = ν

end ExtremeDecomposition.Dynkin.Reading

end
