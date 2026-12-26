module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! # Last passage, Airy sheets and the directed landscape

Dauvergne, Ortmann and Virág, *The directed landscape*, arXiv:1812.00309, June 2021 source.
Rows start at zero in Lean. Index n represents N = n + 1 Brownian paths.
C denotes continuous functions with the topology of uniform convergence on compact sets.
The conventions for ordered endpoints and centering follow the adopted DL-ERRATA in
campaigns/directed-landscape/approvals/2026-12-11-author-scope.md.

| Paper | Definition |
| --- | --- |
| §2.1, E:jump | lastPassage |
| §2.3, T:airy-line | IsParabolicAiryLineEnsembleLaw |
| D:airy-sheet-i, D:airy-sheet | IsAirySheet |
| T:intro-sheet, E:super-exp | IsPreliminarySheet, AreAsymptoticallySmall |
| §1, E:stable-st | sheetLawOfScale, IsMetricComposition |
| D:directed-landscape | IsDirectedLandscapeLaw |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace PathLaws.DirectedLandscape.Reading

/-! ## Last passage across continuous rows (§2.1) -/

/-- Ordered time endpoints x ≤ y in §2.1, with the subtype exposing the order proof. -/
abbrev TimeInterval := {p : ℝ × ℝ // p.1 ≤ p.2}

/-- The row family in §2.1 as a product, in travel order from row n + 1 down to row 1. -/
abbrev RowProfiles (n : ℕ) := Fin (n + 1) → C(ℝ, ℝ)

/-- Jump times in E:jump. Weak order allows several jumps at the same time.
We use the corrected initial inequality of DL-ERRATA, §2.1. -/
def jumpSimplex (n : ℕ) (p : TimeInterval) : Set (Fin n → ℝ) :=
  Icc (fun _ => p.val.1) (fun _ => p.val.2) ∩ {u | Monotone u}

/-- The jump times of E:jump with the initial and final times adjoined. -/
def withEndpoints (n : ℕ) (x y : ℝ) (u : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons x (Fin.snoc u y)

/-- The length of a path in §2.1 sums the increments on its successive rows. -/
noncomputable def pathLength {n : ℕ} (f : RowProfiles n) (p : TimeInterval)
    (u : jumpSimplex n p) : ℝ :=
  ∑ j : Fin (n + 1),
    (f j (withEndpoints n p.val.1 p.val.2 u.val j.succ) -
      f j (withEndpoints n p.val.1 p.val.2 u.val j.castSucc))

/-- The last passage value in §2.1 over all paths crossing these rows. -/
noncomputable def lastPassage {n : ℕ} (f : RowProfiles n) (p : TimeInterval) : ℝ :=
  sSup (range (pathLength f p))

/-! ## Brownian melons and the parabolic Airy line ensemble (§§2.2–2.3 and 4) -/

/-- The minimum gap G(f,g)(0,t) of E:W-Gdef, with s = tr, also at t = 0. -/
noncomputable def minimumGap (f g : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => sInf ((fun r : ℝ≥0 => f (t * r) - g (t * r)) '' Icc 0 1), by
    apply IsCompact.continuous_sInf isCompact_Icc
    exact (f.continuous.comp (continuous_fst.mul continuous_snd)).sub
      (g.continuous.comp (continuous_fst.mul continuous_snd))⟩

/-- The upper path of the two-line melon in E:W-Gdef. -/
noncomputable def upperPath (f g : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => f t - g 0 - minimumGap f g t,
    (f.continuous.sub continuous_const).sub (minimumGap f g).continuous⟩

/-- The lower path of the two-line melon in E:W-Gdef. -/
noncomputable def lowerPath (f g : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => g t - f 0 + minimumGap f g t,
    (g.continuous.sub continuous_const).add (minimumGap f g).continuous⟩

/-- The adjacent transform σᵢ of E:red-decomp acts when both rows are present.
The reversal word only calls the transform on such pairs. -/
noncomputable def adjacentTransform {n : ℕ} (i : ℕ) (f : Fin n → C(ℝ≥0, ℝ)) :
    Fin n → C(ℝ≥0, ℝ) :=
  if h : i + 1 < n then
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, h⟩
    fun j => if j = a then upperPath (f a) (f b)
      else if j = b then lowerPath (f a) (f b) else f j
  else f

/-- The indices k − 1 down to 0 in one sweep of E:red-decomp. -/
def descendingSweep : ℕ → List ℕ
  | 0 => []
  | k + 1 => k :: descendingSweep k

/-- A reduced decomposition of the reversal in E:red-decomp, in application order. -/
def reversalWord : ℕ → List ℕ
  | 0 => []
  | n + 1 => reversalWord n ++ descendingSweep n

/-- The melon Wf of §2.2, computed by the adjacent transformations in §4. -/
noncomputable def melon {n : ℕ} (f : Fin n → C(ℝ≥0, ℝ)) : Fin n → C(ℝ≥0, ℝ) :=
  (reversalWord n).foldl (fun g i => adjacentTransform i g) f

/-- The law of the N-melon of §2.3 for independent input paths of law W.
The Brownian case in Theorem 2.1 uses the Wiener law W. -/
noncomputable def melonLaw (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (N : ℕ+) :
    ProbabilityMeasure (Fin N → C(ℝ≥0, ℝ)) :=
  ProbabilityMeasure.map (Ω := Fin N → C(ℝ≥0, ℝ))
    ⟨Measure.pi (fun _ : Fin N => W.toMeasure), inferInstance⟩ melon

/-- The height scale N^(1/6) in T:airy-line and T:intro-sheet. -/
noncomputable def heightScale (N : ℕ+) : ℝ := (N : ℝ) ^ (1 / 6 : ℝ)

/-- The rescaled time 1 + 2y N^(−1/3) in T:airy-line and T:intro-sheet. -/
noncomputable def endTime (N : ℕ+) (y : ℝ) : ℝ :=
  1 + 2 * y * (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- One rescaled melon row Aᴺᵢ in T:airy-line.
For negative physical time we extend the input path constantly at its initial value.
Each compact window eventually uses only nonnegative times. -/
noncomputable def rescaledRow (N : ℕ+) (f : C(ℝ≥0, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun y => heightScale N *
    (f (endTime N y).toNNReal - 2 * Real.sqrt (N : ℝ) - 2 * y * heightScale N), by
    dsimp [endTime, heightScale]
    fun_prop⟩

/-- The law of the N rescaled rows in T:airy-line. -/
noncomputable def rescaledMelonLaw (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (N : ℕ+) :
    ProbabilityMeasure (Fin N → C(ℝ, ℝ)) :=
  (melonLaw W N).map (fun f i => rescaledRow N (f i))

/-- The parabolic Airy line ensemble 𝒜 is identified by the weak limit in Theorem 2.1.
The limit in the product of compact-open topologies fixes the law, including strict order.
Row 0 represents 𝒜₁. Padding beyond the N rows leaves any fixed prefix intact eventually. -/
def IsParabolicAiryLineEnsembleLaw (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ))) : Prop :=
  ∃ W : ProbabilityMeasure C(ℝ≥0, ℝ),
    IsBrownianReal (fun t w => w t) W.toMeasure ∧
    ∃ Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)),
      (∀ n, (Q n).toMeasure =
        (rescaledMelonLaw W ⟨n + 1, Nat.succ_pos n⟩).toMeasure.map
          (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) ∧
      Tendsto Q atTop (𝓝 P)

/-! ## The Airy sheet (§§1 and 8) -/

/-- Diagonal translation of the sheet in D:airy-sheet (i). -/
def diagonalShift (t : ℝ) (S : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => S (p.1 + t, p.2 + t), by fun_prop⟩

/-- D:airy-sheet (ii) reads the ensemble from level k + 1 down to level 1. -/
def descendingRows (k : ℕ) (A : ℕ → C(ℝ, ℝ)) : RowProfiles k :=
  fun j => A (k - j.val)

/-- E:Airy-sheet-i uses the start −√((k+1)/(2x)) at all sufficiently high levels k + 1.
The cutoff can depend on the sample and the rational triple. Both intervals must be ordered. -/
def HasPassageDifference (A : ℕ → C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ))
    (x : Ioi (0 : ℚ)) (y z : ℚ) : Prop :=
  ∀ᶠ k : ℕ in atTop,
    ∃ (hy : -Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x.val)) ≤ y)
      (hz : -Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x.val)) ≤ z),
      lastPassage (descendingRows k A) ⟨(-Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x.val)), z), hz⟩ -
        lastPassage (descendingRows k A) ⟨(-Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * x.val)), y), hy⟩ =
        S (x.val, z) - S (x.val, y)

/-- The Airy sheet law of D:airy-sheet-i and D:airy-sheet.
One coupling identifies the top row and all rational differences in E:Airy-sheet-i.
Eventual equality expresses the random cutoff. The first valid tail gives a measurable cutoff. -/
def IsAirySheet (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) : Prop :=
  (∀ t : ℝ, σ.toMeasure.map (diagonalShift t) = σ.toMeasure) ∧
  ∃ π : ProbabilityMeasure ((ℕ → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)),
    IsParabolicAiryLineEnsembleLaw (π.map Prod.fst) ∧ π.map Prod.snd = σ ∧
    ∀ᵐ w ∂π.toMeasure,
      (∀ y : ℝ, w.2 (0, y) = w.1 0 y) ∧
      ∀ (x : Ioi (0 : ℚ)) (y z : ℚ), HasPassageDifference w.1 w.2 x y z

/-! ## The Brownian coupling (§§1 and 8) -/

/-- The two independent Brownian halves of a row Bᵢ in T:airy-sheet. -/
def IsTwoSidedBrownian {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → C(ℝ, ℝ)) (μ : Measure Ω) : Prop :=
  IsBrownianReal (fun t w => B w (t : ℝ)) μ ∧
  IsBrownianReal (fun t w => B w (-(t : ℝ))) μ ∧
  IndepFun (fun w (t : ℝ≥0) => B w (t : ℝ)) (fun w (t : ℝ≥0) => B w (-(t : ℝ))) μ

/-- The product of the sheet space and all Brownian row spaces in Theorem 8.3. -/
abbrev CouplingSpace := C(ℝ × ℝ, ℝ) × (∀ n : ℕ, RowProfiles n)

/-- The starting point x̄ = 2x N^(−1/3) in T:intro-sheet. -/
noncomputable def startTime (N : ℕ+) (x : ℝ) : ℝ :=
  2 * x * (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- The preliminary sheet 𝒮ₙ of §8 with the T:intro-sheet drift 2(y−x)N^(1/6).
DL-ERRATA prescribes a continuous extension. We collapse reversed intervals at the start.
Every compact set eventually lies in the ordered region. -/
def IsPreliminarySheet {n : ℕ} (B : RowProfiles n) (F : C(ℝ × ℝ, ℝ)) : Prop :=
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  ∀ x y : ℝ, F (x, y) = heightScale N *
    (lastPassage B ⟨(startTime N x, max (startTime N x) (endTime N y)), le_max_left _ _⟩ -
      2 * Real.sqrt (N : ℝ) - 2 * (y - x) * heightScale N)

/-- The Brownian last passage formula of T:intro-sheet where x̄ ≤ ŷ. -/
def HasSheetExpansion {n : ℕ} (B : RowProfiles n) (S o : C(ℝ × ℝ, ℝ)) : Prop :=
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  ∀ (x y : ℝ) (hxy : startTime N x ≤ endTime N y),
    lastPassage B ⟨(startTime N x, endTime N y), hxy⟩ =
      2 * Real.sqrt (N : ℝ) + 2 * (y - x) * heightScale N +
        (N : ℝ) ^ (-(1 / 6 : ℝ)) * (S + o) (x, y)

/-- The exponential weight a^(sup_K |o|^(3/2)) of E:super-exp on a compact K. -/
noncomputable def errorWeight (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (a : Ioi (1 : ℝ)) (o : C(ℝ × ℝ, ℝ)) : ℝ :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  a.val ^ (‖o.restrict K‖ ^ ((3 : ℝ) / 2))

/-- Asymptotically small errors in E:super-exp, with eventual integrability as in
campaigns/directed-landscape/approvals/2026-12-16-headline-coupling-integrability.md. -/
def AreAsymptoticallySmall {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (o : ℕ → Ω → C(ℝ × ℝ, ℝ)) : Prop :=
  (∀ n, Measurable (o n)) ∧
  ∀ (K : Set (ℝ × ℝ)) (hK : IsCompact K), ∃ a : Ioi (1 : ℝ),
    (∀ᶠ n : ℕ in atTop, Integrable (fun w => errorWeight K hK a (o n w)) μ) ∧
    Tendsto (fun n => ∫ w, errorWeight K hK a (o n w) ∂μ) atTop (𝓝 1)

/-! ## Scaling and metric composition (§§1 and 9) -/

/-- For duration d > 0 the sheet has scale d^(1/3), as in D:directed-landscape (I). -/
noncomputable def scaledSheet (d : Ioi (0 : ℝ)) (S : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  d.val ^ ((1 : ℝ) / 3) • S.comp ⟨fun p =>
    (p.1 * d.val ^ (-(2 : ℝ) / 3), p.2 * d.val ^ (-(2 : ℝ) / 3)), by fun_prop⟩

/-- The law of 𝒮ₛ(x,y) = s 𝒮(x/s²,y/s²) in §1, using duration s³. -/
noncomputable def sheetLawOfScale (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (s : ℝ)
    (hs : 0 < s) : Measure C(ℝ × ℝ, ℝ) :=
  σ.toMeasure.map (scaledSheet ⟨s ^ 3, pow_pos hs 3⟩)

/-- E:stable-st with the maximum attained, as in the introduction. -/
def IsMetricComposition (S T Q : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ x z : ℝ, IsGreatest (range fun y : ℝ => S (x, y) + T (y, z)) (Q (x, z))

/-! ## The directed landscape (§10) -/

/-- The domain ℝ⁴↑ of Definition 10.1 stores (x,s;y,t) as (x,y,s,t).
The subtype inherits the topology of the four coordinates. -/
abbrev LandscapeDomain := {p : Fin 4 → ℝ // p 2 < p 3}

scoped notation "ℝ⁴↑" => LandscapeDomain

/-- A pair (x,s;y,t) of space-time points with increasing times. -/
def landscapePoint (x y s t : ℝ) (hst : s < t) : ℝ⁴↑ :=
  ⟨![x, y, s, t], hst⟩

/-- The increment ℒ(·,s;·,t) of D:directed-landscape (I). -/
noncomputable def increment (s t : ℝ) (hst : s < t) (L : C(ℝ⁴↑, ℝ)) : C(ℝ × ℝ, ℝ) :=
  L.comp ⟨fun p => landscapePoint p.1 p.2 s t hst, by
    unfold landscapePoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop⟩

/-- The metric composition law E:land-metric at every intermediate time.
The upper bound and the maximizing point hold for every pair of spatial endpoints. -/
def HasMetricComposition (L : C(ℝ⁴↑, ℝ)) : Prop :=
  ∀ (x y r s t : ℝ) (hrs : r < s) (hst : s < t),
    (∀ z : ℝ, L (landscapePoint x z r s hrs) + L (landscapePoint z y s t hst) ≤
      L (landscapePoint x y r t (hrs.trans hst))) ∧
    ∃ z : ℝ, L (landscapePoint x z r s hrs) + L (landscapePoint z y s t hst) =
      L (landscapePoint x y r t (hrs.trans hst))

/-- D:directed-landscape (I)–(III). One Airy sheet law gives all increment laws.
Disjoint open intervals may share endpoints. Composition holds simultaneously almost surely. -/
def IsDirectedLandscapeLaw (P : ProbabilityMeasure C(ℝ⁴↑, ℝ)) : Prop :=
  ∃ σ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet σ ∧
    (∀ (s t : ℝ) (hst : s < t),
      P.toMeasure.map (increment s t hst) =
        σ.toMeasure.map (scaledSheet ⟨t - s, sub_pos.mpr hst⟩)) ∧
    (∀ (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i),
      (∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) →
      iIndepFun (fun i L => increment (s i) (t i) (hst i) L) P.toMeasure) ∧
    ∀ᵐ L ∂P.toMeasure, HasMetricComposition L

end PathLaws.DirectedLandscape.Reading

end
