module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PathLaws.Macdonald.Defs.Basic

/-! The homogeneous symmetric subspace, restriction, and the scalar product
on power-sum coordinates of Borodin–Corwin `MacSymFnSec`. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail
open scoped BigOperators

noncomputable section

/-- The degree-`d` symmetric subspace of the polynomial ring in `N + 1` variables.
The basis functions are Mathlib's `MvPolynomial.msymm` and `MvPolynomial.psumPart`. -/
def homogeneousSymmetricSubmodule (R : Type*) [CommSemiring R] (N d : ℕ) :
    Submodule R (MvPolynomial (Fin (N + 1)) R) :=
  (MvPolynomial.symmetricSubalgebra (Fin (N + 1)) R).toSubmodule ⊓
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R d

/-- Borodin–Corwin `MacSymFnSec` restriction by zeroing variables above the smaller rank. -/
def restrictVariables (R : Type*) [CommSemiring R] (M N : ℕ) :
    MvPolynomial (Fin (M + 1)) R →ₐ[R] MvPolynomial (Fin (N + 1)) R :=
  MvPolynomial.bind₁ fun i => if h : i.val < N + 1 then MvPolynomial.X ⟨i.val, h⟩ else 0

/-- Strict dominance in a fixed degree, expressed by prefix sums of the padded rows,
as in the monomial triangularity of Borodin–Corwin `MacSymFnSec`. -/
def StrictDominance {N : ℕ} (mu lam : QPartition N) : Prop :=
  partitionSize mu = partitionSize lam ∧ mu ≠ lam ∧
    ∀ k : Fin (N + 1),
      (∑ i ∈ Finset.univ.filter (· ≤ k), mu.1 i) ≤
        ∑ i ∈ Finset.univ.filter (· ≤ k), lam.1 i

/-- The diagonal scalar product entry `z_ν(q,t)` of Borodin–Corwin `MacSymFnSec`. -/
def macdonaldZ (q : QParameter) (t : TParameter) {d : ℕ} (nu : Nat.Partition d) : ℂ :=
  ∏ r ∈ nu.parts.toFinset,
    (((r : ℂ) * (1 - (q.1 : ℂ) ^ r) / (1 - (t.1 : ℂ) ^ r)) ^ (nu.parts.count r) *
      ((nu.parts.count r).factorial : ℂ))

/-- The symmetric-function scalar product of Borodin–Corwin `MacSymFnSec`, in
power-sum coordinates of one degree, extended bilinearly to complex coefficients. -/
def macdonaldPowerSumPair (q : QParameter) (t : TParameter) {d : ℕ}
    (a b : Nat.Partition d → ℂ) : ℂ :=
  ∑ nu, a nu * b nu * macdonaldZ q t nu

end

end PathLaws.Macdonald
