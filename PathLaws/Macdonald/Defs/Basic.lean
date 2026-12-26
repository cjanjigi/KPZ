module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import PathLaws.Polymer.OCY.QWhittakerLimitDefs

/-! Partitions and parameters for finite-rank Macdonald polynomials. The rank is `N + 1`. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail
open scoped BigOperators

noncomputable section

/-- The second Macdonald parameter in Borodin–Corwin `MacSymFnSec` and
`qwhittakersec`, including the q-Whittaker specialization. -/
abbrev TParameter := Set.Ico (0 : ℝ) 1

/-- The q-Whittaker value of the second parameter, Borodin–Corwin `134`. -/
def zeroT : TParameter := ⟨0, le_rfl, zero_lt_one⟩

/-- The size of a partition, with its zero parts included in the finite sum. -/
def partitionSize {N : ℕ} (lam : QPartition N) : ℕ := ∑ i, lam.1 i

/-- The partitions of size `d` and length at most `N + 1` in Borodin–Corwin
`MacSymFnSec`. Each entry of such a partition is at most `d`. -/
def partitionsOfSize (N d : ℕ) : Finset (QPartition N) := by
  classical
  let rows := (Finset.univ : Finset (Fin (N + 1) → Fin (d + 1))).filter
    (fun a => Antitone (fun i => (a i).val) ∧ (∑ i, (a i).val) = d)
  exact rows.attach.image fun a =>
    ⟨fun i => (a.1 i).val, (Finset.mem_filter.mp a.2).2.1⟩

/-- Read the first `M + 1` parts of a partition, extending by zero where needed.
For `N ≤ M` this is the zero padding used in `MacSymFnSec` of Borodin–Corwin. -/
def padPartition (N M : ℕ) (lam : QPartition N) : QPartition M := by
  refine ⟨fun i => if h : i.val < N + 1 then lam.1 ⟨i.val, h⟩ else 0, ?_⟩
  intro i j hij
  by_cases hj : j.val < N + 1
  · have hi : i.val < N + 1 := lt_of_le_of_lt (show i.val ≤ j.val from hij) hj
    simpa only [dite_eq_left hi, dite_eq_left hj] using
      (lam.2 (show (⟨i.val, hi⟩ : Fin (N + 1)) ≤ ⟨j.val, hj⟩ from hij))
  · simp [hj]

/-- The multiset partition obtained by forgetting the order and zero padding. -/
def toNatPartition {N : ℕ} (lam : QPartition N) : Nat.Partition (partitionSize lam) :=
  Nat.Partition.ofSums _ (Finset.univ.val.map lam.1) rfl

end

end PathLaws.Macdonald
