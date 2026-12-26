module

public import KPZHorizon.Horizon.Reading.Setting

/-! # Stationary polymers and last passage along down-right paths

Groathouse, Rassoul-Agha, Seppäläinen and Sorensen,
*Jointly invariant measures for the Kardar–Parisi–Zhang equation* (arXiv:2309.17276v3).
Ruixuan Zhang, *A Direct Stein Proof of the Burke Property for the Stationary
O’Connell–Yor Polymer* (arXiv:2609.18214v1). The reference mass includes the cases
of zero and one jump (ZH-E1).
The errata keys refer to campaigns/kpz-horizon/ERRATA.md.

| Source | Lean |
| --- | --- |
| Zhang, `cor:Burke` | pathOutput, freeEnergyOutput |
| Zhang, `cor:BLPP-Burke` | lppOutput |
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Horizon.Reading

noncomputable section

/-- The successive corners of a down-right path are weakly decreasing. -/
abbrev DownRightPath (n : ℕ+) := {x : Fin n.val → ℝ // Antitone x}

/-- The environment B has one continuous path for each of the n + 1 levels. -/
abbrev FiniteEnvironment (n : ℕ) := Fin (n + 1) → C(ℝ, ℝ)

/-- The positive polymer parameter β in the reference law. -/
abbrev QueueRate := {r : ℝ // 0 < r}

/-- The m-jump normalization β⁻ᵐ. -/
def normalization (β : QueueRate) (m : ℕ) : ℝ := (β.val ^ m)⁻¹

/-- A candidate list of m jump times. -/
abbrev JumpTimes (m : ℕ) := Fin m → ℝ

/-- Adjoin the initial time zero to a list of jump times. -/
def jump {m : ℕ} (γ : JumpTimes m) (j : Fin (m + 1)) : ℝ :=
  if h : j.val = 0 then 0 else γ ⟨j.val - 1, by omega⟩

/-- Admissible jumps run forward from zero in strictly increasing order. -/
def jumpSimplex (m : ℕ) : Set (JumpTimes m) :=
  {γ | StrictMono (jump γ)}

/-- One exponential jump of rate β or the terminal point mass. -/
def oneJumpLaw (β : QueueRate) (k : Fin 2) : Measure ℝ :=
  if k = 0 then
    (volume.restrict (Ioi 0)).withDensity
      (fun γ => ENNReal.ofReal (β.val * Real.exp (-β.val * γ)))
  else Measure.dirac 0

/-- The reference jump law includes the empty sequence and one-jump cases. -/
def jumpReference (β : QueueRate) (m : ℕ) : Measure (JumpTimes m) :=
  if m = 0 then Measure.dirac (fun _ => 0)
  else if m = 1 then
    (oneJumpLaw β 0).map (fun γ _ => γ)
  else
    (volume.restrict (jumpSimplex m)).withDensity
      (fun γ => ENNReal.ofReal (β.val ^ m * Real.exp (-β.val * jump γ (Fin.last m))))

/-- The Brownian path energy H from position x on line k. -/
def energy {n : ℕ} (B : FiniteEnvironment n) (x : ℝ) (k : Fin (n + 1))
    (γ : JumpTimes (n - k.val)) : ℝ :=
  B (Fin.last n) (x + jump γ (Fin.last (n - k.val))) +
    ∑ j : Fin (n - k.val),
      (B ⟨k.val + j.val, by omega⟩ (x + jump γ j.succ) -
        B ⟨k.val + j.val, by omega⟩ (x + jump γ j.castSucc))

/-- The polymer weight exp(βH) of a jump sequence. -/
def weight {n : ℕ} (β : QueueRate) (B : FiniteEnvironment n)
    (x : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) : ℝ :=
  Real.exp (β.val * energy B x k γ)

/-- At every start the partition integral exists with strictly positive normalized mass. -/
def HasPartitionIntegrals {n : ℕ} (β : QueueRate) (B : FiniteEnvironment n) : Prop :=
  ∀ (x : ℝ) (k : Fin (n + 1)),
    Integrable (weight β B x k) (jumpReference β (n - k.val)) ∧
      0 < normalization β (n - k.val) * ∫ γ, weight β B x k γ ∂jumpReference β (n - k.val)

/-- The allowed environments have finite positive partition functions at every start. -/
abbrev Model (β : QueueRate) (n : ℕ) := {B : FiniteEnvironment n // HasPartitionIntegrals β B}

/-- The stationary partition function Z including the empty path at the last level. -/
def partition {β : QueueRate} {n : ℕ} (M : Model β n) (x : ℝ)
    (k : Fin (n + 1)) : ℝ :=
  normalization β (n - k.val) * ∫ γ, weight β M.val x k γ ∂jumpReference β (n - k.val)

/-- The vertical ratio G of successive partition functions. -/
def verticalRatio {β : QueueRate} {n : ℕ} (M : Model β n) (x : ℝ) (i : Fin n) : ℝ :=
  partition M x i.succ / partition M x i.castSucc

/-- The free energy F is the logarithm of the partition function divided by β. -/
def freeEnergy {β : QueueRate} {n : ℕ} (M : Model β n) (x : ℝ)
    (k : Fin (n + 1)) : ℝ := β.val⁻¹ * Real.log (partition M x k)

/-- The endpoint segments are rays and each interior segment lies between corners. -/
def horizontalInterval {n : ℕ+} (x : DownRightPath n) (k : Fin (n.val + 1)) : Set ℝ≥0 :=
  if hk : 0 < k.val ∧ k.val < n.val then
    {s | s.val ≤ x.val ⟨k.val - 1, by omega⟩ - x.val ⟨k.val, hk.2⟩}
  else univ

/-- Read the horizontal increments from the path corner in the traversal direction. -/
def horizontalAlong {n : ℕ+} (f : Fin (n.val + 1) → ℝ → ℝ)
    (x : DownRightPath n) (k : Fin (n.val + 1)) (s : horizontalInterval x k) : ℝ :=
  if k = 0 then
    f 0 (x.val ⟨0, n.pos⟩ + s.val.val) - f 0 (x.val ⟨0, n.pos⟩)
  else if ht : k.val = n.val then
    f k (x.val ⟨n.val - 1, by have hn := n.pos; omega⟩) -
      f k (x.val ⟨n.val - 1, by have hn := n.pos; omega⟩ - s.val.val)
  else
    f k (x.val ⟨k.val, by omega⟩ + s.val.val) - f k (x.val ⟨k.val, by omega⟩)

/-- The horizontal free-energy process along the kth segment. -/
def horizontal {β : QueueRate} {n : ℕ+} (M : Model β n.val)
    (x : DownRightPath n) (k : Fin (n.val + 1)) : horizontalInterval x k → ℝ :=
  horizontalAlong (fun k u => freeEnergy M u k) x k

/-- A standard Brownian motion on an interval with continuous paths almost surely. -/
def IsStandardBrownianOn {Ω : Type*} [MeasurableSpace Ω] (I : Set ℝ≥0)
    (X : I → Ω → ℝ) (P : Measure Ω) : Prop :=
  0 ∈ I ∧ (∀ t, HasLaw (X t) (gaussianReal 0 t.val) P) ∧
    (∀ (m : ℕ) (t : Fin (m + 1) → I), StrictMono (fun j => (t j).val) →
      iIndepFun (fun j : Fin m => fun ω => X (t j.succ) ω - X (t j.castSucc) ω) P ∧
        ∀ j : Fin m, HasLaw (fun ω => X (t j.succ) ω - X (t j.castSucc) ω)
          (gaussianReal 0 ((t j.succ).val - (t j.castSucc).val)) P) ∧
    ∀ᵐ ω ∂P, Continuous (fun t => X t ω)

/-- The path records horizontal paths and real vertical increments together. -/
def OutputSpace {n : ℕ+} (x : DownRightPath n) : Fin (n.val + 1) ⊕ Fin n.val → Type
  | Sum.inl k => horizontalInterval x k → ℝ
  | Sum.inr _ => ℝ

instance outputSpaceMeasurable {n : ℕ+} (x : DownRightPath n)
    (j : Fin (n.val + 1) ⊕ Fin n.val) : MeasurableSpace (OutputSpace x j) := by
  cases j with
  | inl k => exact inferInstanceAs (MeasurableSpace (horizontalInterval x k → ℝ))
  | inr i => exact inferInstanceAs (MeasurableSpace ℝ)

/-- Horizontal free energies and vertical ratios along the given path. -/
def pathOutput {β : QueueRate} {n : ℕ+} (x : DownRightPath n) :
    (j : Fin (n.val + 1) ⊕ Fin n.val) → Model β n.val → OutputSpace x j
  | Sum.inl k => fun M => horizontal M x k
  | Sum.inr i => fun M => verticalRatio M (x.val i) i

/-- The difference of the free energies between consecutive levels. -/
def verticalEnergy {β : QueueRate} {n : ℕ} (M : Model β n) (x : ℝ) (i : Fin n) : ℝ :=
  freeEnergy M x i.succ - freeEnergy M x i.castSucc

/-- The path records the free-energy increments on both kinds of steps. -/
def freeEnergyOutput {β : QueueRate} {n : ℕ+} (x : DownRightPath n) :
    (j : Fin (n.val + 1) ⊕ Fin n.val) → Model β n.val → OutputSpace x j
  | Sum.inl k => fun M => horizontal M x k
  | Sum.inr i => fun M => verticalEnergy M (x.val i) i

/-- The law of the transformed gamma variable β⁻¹ log G. -/
def scaledLogGammaLaw (β : QueueRate) : Measure ℝ :=
  ((gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹).comap (Subtype.val : QueueRate → ℝ)).map
    (fun g => β.val⁻¹ * Real.log g.val)

/-- The closed simplex permits coinciding jumps for last passage. -/
def closedSimplex (m : ℕ) : Set (JumpTimes m) := {γ | Monotone (jump γ)}

/-- The last-passage energy subtracts the final jump time. -/
def lastPassageEnergy {n : ℕ} (B : FiniteEnvironment n) (x : ℝ)
    (k : Fin (n + 1)) (γ : closedSimplex (n - k.val)) : ℝ :=
  energy B x k γ.val - jump γ.val (Fin.last (n - k.val))

/-- The set of competing path energies is bounded above at every start point. -/
def HasLastPassageBounds {n : ℕ} (B : FiniteEnvironment n) : Prop :=
  ∀ (x : ℝ) (k : Fin (n + 1)), BddAbove (range (lastPassageEnergy B x k))

/-- Environments satisfying the bounds for all last-passage values. -/
abbrev LastPassageModel (n : ℕ) := {B : FiniteEnvironment n // HasLastPassageBounds B}

/-- The last-passage value L is the supremum over all admissible jump times. -/
def lastPassage {n : ℕ} (M : LastPassageModel n) (x : ℝ) (k : Fin (n + 1)) : ℝ :=
  sSup (range (lastPassageEnergy M.val x k))

/-- The signed vertical increment in last passage. -/
def lppVertical {n : ℕ} (M : LastPassageModel n) (x : ℝ) (i : Fin n) : ℝ :=
  lastPassage M x i.succ - lastPassage M x i.castSucc

/-- The horizontal Brownian paths and vertical increments along the last-passage path. -/
def lppOutput {n : ℕ+} (x : DownRightPath n) :
    (j : Fin (n.val + 1) ⊕ Fin n.val) → LastPassageModel n.val → OutputSpace x j
  | Sum.inl k => fun M => horizontalAlong (fun k u => lastPassage M u k) x k
  | Sum.inr i => fun M => lppVertical M (x.val i) i

end

end KPZHorizon.Horizon.Reading
