module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import PathLaws.Macdonald.Defs.Polynomials

/-! The homogeneous Cauchy kernel and its coefficients at the Plancherel specialization. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail
open scoped BigOperators

noncomputable section

/-- The power-sum expansion of the degree-`d` Cauchy kernel in Borodin–Corwin
`eqn12` and `PIeqn`. The first alphabet is evaluated and the second is formal. -/
def macdonaldCauchyDegree {M N : ℕ} (d : ℕ) (q : QParameter) (t : TParameter)
    (x : Fin (M + 1) → ℂ) : MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ nu : Nat.Partition d,
    MvPolynomial.C
      ((nu.parts.map (fun r => ∑ i, x i ^ r)).prod / macdonaldZ q t nu) *
      MvPolynomial.psumPart (Fin (N + 1)) ℂ nu

/-- The one-factor coefficient in Borodin–Corwin `qSec` for the ratio
`(a x; q)_∞ / (x; q)_∞`. -/
def qBinomialCoeff (q : QParameter) (a : ℂ) (n : ℕ) : ℂ :=
  qPochhammer q a n / qPochhammer q (q.1 : ℂ) n

/-- The formal product in Borodin–Corwin `eqn12`, with its one-variable
factors expanded by the q-binomial theorem and its first alphabet evaluated. -/
def macdonaldCauchyProduct {M N : ℕ} (q : QParameter) (t : TParameter)
    (x : Fin (M + 1) → ℂ) : MvPowerSeries (Fin (N + 1)) ℂ := by
  classical
  let factor (i : Fin (M + 1)) (j : Fin (N + 1)) : MvPowerSeries (Fin (N + 1)) ℂ :=
    fun a =>
      if a = Finsupp.single j (a j) then qBinomialCoeff q (t.1 : ℂ) (a j) * x i ^ (a j)
      else 0
  exact ∏ i, ∏ j, factor i j

/-- The q-Whittaker Plancherel coefficient for Borodin–Corwin `tag1` and
`PIeqn`. In stable rank, the degree-`d` squarefree coefficient of `Q_λ`
kills all power-sum products except `p₁^d`, on which it gives `d!`. -/
def qWhittakerPlancherelCoeff (N : ℕ) (q : QParameter) (γ : ℂ) (lam : QPartition N) : ℂ :=
  let d := partitionSize lam
  let M := max N d
  let a : Fin (M + 1) → ℕ := fun j => if j.val < d then 1 else 0
  ((γ * (1 - (q.1 : ℂ))) ^ d / (d.factorial : ℂ)) *
    macdonaldB N q zeroT lam *
    (macdonaldPPoly M q zeroT (padPartition N M lam)).coeff
      (Finsupp.equivFunOnFinite.symm a)

end

end PathLaws.Macdonald
