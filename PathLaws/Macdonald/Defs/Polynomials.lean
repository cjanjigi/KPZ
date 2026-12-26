module

public import PathLaws.Macdonald.Defs.Bases

/-! The finite tableau formula for Macdonald `P` and the dual polynomials `Q`. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail
open scoped BigOperators

noncomputable section

/-- Consecutive rows of a tableau interlace as in Borodin–Corwin `135`. -/
def Interlaces {k : ℕ} (mu : Fin k → ℕ) (lam : Fin (k + 1) → ℕ) : Prop :=
  ∀ i : Fin k, lam i.castSucc ≥ mu i ∧ mu i ≥ lam i.succ

/-- The branching weight `ψ` in Borodin–Corwin `piereFormPsi`.
Including zero parts of the lower row adds only cancelling factors. -/
def macdonaldPsi {k : ℕ} (q : QParameter) (t : TParameter)
    (mu : Fin k → ℕ) (lam : Fin (k + 1) → ℕ) (_h : Interlaces mu lam) : ℂ :=
  let f (u : ℂ) := qPochhammerInf q ((t.1 : ℂ) * u) / qPochhammerInf q ((q.1 : ℂ) * u)
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (i ≤ ·),
    let b := (t.1 : ℂ) ^ (j.val - i.val)
    f ((q.1 : ℂ) ^ (mu i - mu j) * b) *
      f ((q.1 : ℂ) ^ (lam i.castSucc - lam j.succ) * b) /
      (f ((q.1 : ℂ) ^ (lam i.castSucc - mu j) * b) *
        f ((q.1 : ℂ) ^ (mu i - lam j.succ) * b))

/-- The Macdonald polynomial from the tableau formula of Borodin–Corwin `7.13'`.
The top row bounds all entries, and the differences of successive row sizes
give the monomial exponents. -/
def macdonaldPPoly (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) : MvPolynomial (Fin (N + 1)) ℂ := by
  classical
  let Array := (Σ k : Fin N, Fin (k.val + 1)) → Fin (lam.1 0 + 1)
  let entry (a : Array) (k : Fin (N + 1)) (i : Fin (k.val + 1)) : ℕ :=
    if h : k.val < N then (a ⟨⟨k.val, h⟩, i⟩).val
    else lam.1 ⟨i.val, by omega⟩
  let interlaces (a : Array) : Prop := ∀ k : Fin N,
    Interlaces (entry a k.castSucc) (entry a k.succ)
  let degree (a : Array) (k : Fin (N + 1)) : ℕ :=
    (∑ i : Fin (k.val + 1), entry a k i) -
      ∑ i : Fin k.val, entry a ⟨k.val - 1, by omega⟩
        ⟨i.val, by change i.val < k.val - 1 + 1; omega⟩
  let arrays := (Finset.univ : Finset Array).filter interlaces
  exact ∑ a ∈ arrays.attach,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (degree a.1))
      (∏ k : Fin N, macdonaldPsi q t (entry a.1 k.castSucc) (entry a.1 k.succ)
        ((Finset.mem_filter.mp a.2).2 k))

/-- The arm-leg product `b_λ` of Macdonald VI (6.19), for the dual
normalization in Borodin–Corwin `MacSymFnSec`. -/
def macdonaldB (N : ℕ) (q : QParameter) (t : TParameter) (lam : QPartition N) : ℂ :=
  ∏ i : Fin (N + 1), ∏ c ∈ Finset.range (lam.1 i),
    let arm := lam.1 i - (c + 1)
    let leg := (Finset.univ.filter (fun j => i < j ∧ c < lam.1 j)).card
    (1 - (q.1 : ℂ) ^ arm * (t.1 : ℂ) ^ (leg + 1)) /
      (1 - (q.1 : ℂ) ^ (arm + 1) * (t.1 : ℂ) ^ leg)

/-- The polynomial `Q_λ = b_λ P_λ`, with the dual normalization of
Borodin–Corwin `MacSymFnSec`. -/
def macdonaldQPoly (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) : MvPolynomial (Fin (N + 1)) ℂ :=
  macdonaldB N q t lam • macdonaldPPoly N q t lam

/-- The common denominator of the coefficients in the Borodin–Corwin
`prop5` difference operators, using all ordered pairs of distinct variables. -/
def macdonaldDifferenceDenominator (N : ℕ) : MvPolynomial (Fin (N + 1)) ℂ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X j)

/-- The difference operator from Borodin–Corwin `prop5`, multiplied by its
common denominator. The scalar `t^(r*(r-1)/2)` is factored out so that the
operator is available also at `t = 0`. -/
def macdonaldDifferenceNumerator (N : ℕ) (q : QParameter) (t : TParameter) (r : ℕ)
    (f : MvPolynomial (Fin (N + 1)) ℂ) : MvPolynomial (Fin (N + 1)) ℂ := by
  classical
  exact ∑ I ∈ Finset.univ.powersetCard r,
    (∏ i, ∏ j ∈ Finset.univ.erase i,
      if i ∈ I ∧ j ∉ I then MvPolynomial.C (t.1 : ℂ) * MvPolynomial.X i - MvPolynomial.X j
      else MvPolynomial.X i - MvPolynomial.X j) *
    MvPolynomial.bind₁ (fun i =>
      if i ∈ I then MvPolynomial.C (q.1 : ℂ) * MvPolynomial.X i else MvPolynomial.X i) f

/-- The diagonal entry of the difference operator in Borodin–Corwin `prop5`
with the same scalar prefactor removed as in `macdonaldDifferenceNumerator`. -/
def macdonaldDifferenceEigenvalue (N : ℕ) (q : QParameter) (t : TParameter) (r : ℕ)
    (lam : QPartition N) : ℂ :=
  ∑ I ∈ Finset.univ.powersetCard r,
    (q.1 : ℂ) ^ (∑ i ∈ I, lam.1 i) *
      (t.1 : ℂ) ^ ((∑ i ∈ I, (N - i.val)) - r * (r - 1) / 2)

open scoped Classical in
/-- The monic dominance-triangular expansion in the monomial basis of
Borodin–Corwin `MacSymFnSec`. -/
def IsMacdonaldMonic {N : ℕ} (lam : QPartition N)
    (f : MvPolynomial (Fin (N + 1)) ℂ) : Prop :=
  ∃ a : QPartition N → ℂ,
    f = MvPolynomial.msymm (Fin (N + 1)) ℂ (toNatPartition lam) +
      ∑ mu ∈ (partitionsOfSize N (partitionSize lam)).filter (StrictDominance · lam),
        a mu • MvPolynomial.msymm (Fin (N + 1)) ℂ (toNatPartition mu)

/-- The simultaneous difference eigenvalue equation of Borodin–Corwin `prop5`
in cleared form, with the common scalar power of `t` removed. -/
def IsMacdonaldEigenpolynomial {N : ℕ} (q : QParameter) (t : TParameter)
    (lam : QPartition N) (f : MvPolynomial (Fin (N + 1)) ℂ) : Prop :=
  ∀ r : Fin (N + 1), macdonaldDifferenceNumerator N q t (r.val + 1) f =
    macdonaldDifferenceDenominator N * (macdonaldDifferenceEigenvalue N q t (r.val + 1) lam • f)

end

end PathLaws.Macdonald
