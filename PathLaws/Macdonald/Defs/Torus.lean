module

public import PathLaws.Macdonald.Defs.Basic

/-! The angle-coordinate weight, guarded scalar product and squared norm
of Borodin–Corwin `torusSec`. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail MeasureTheory
open scoped BigOperators

noncomputable section

/-- Unit-circle coordinates for the torus scalar product of Borodin–Corwin `torusSec`. -/
def torusPoint {N : ℕ} (θ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℂ :=
  Complex.exp (Complex.I * (θ j : ℂ))

/-- The ordered off-diagonal weight of Borodin–Corwin `torusSec`, evaluated at
the unit-circle coordinates. -/
def macdonaldTorusWeight (N : ℕ) (q : QParameter) (t : TParameter)
    (θ : Fin (N + 1) → ℝ) : ℂ :=
  ∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j,
    qPochhammerInf q (torusPoint θ j / torusPoint θ k) /
      qPochhammerInf q ((t.1 : ℂ) * (torusPoint θ j / torusPoint θ k))

/-- The integrand of Borodin–Corwin `torusSec` with the angle and factorial normalization. -/
def torusPairIntegrand (N : ℕ) (q : QParameter) (t : TParameter)
    (f g : (Fin (N + 1) → ℂ) → ℂ) (θ : Fin (N + 1) → ℝ) : ℂ :=
  f (torusPoint θ) * (star (g (torusPoint θ)) * macdonaldTorusWeight N q t θ) /
    ((2 * (Real.pi : ℂ)) ^ (N + 1) * ((N + 1).factorial : ℂ))

/-- The torus pairing of Borodin–Corwin `torusSec` on the angle box, for functions
whose weighted product is integrable. -/
def macdonaldTorusPair (N : ℕ) (q : QParameter) (t : TParameter)
    (f g : (Fin (N + 1) → ℂ) → ℂ)
    (_h : IntegrableOn (torusPairIntegrand N q t f g) (qPlancherelTorus N)) : ℂ :=
  ∫ θ in qPlancherelTorus N, torusPairIntegrand N q t f g θ

/-- The squared torus norm product of Borodin–Corwin `9ex1d`. Only the
original adjacent gaps contribute when `t = 0`. -/
def macdonaldTorusNormSq (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) : ℂ :=
  ∏ i : Fin (N + 1),
    ∏ j ∈ Finset.univ.filter (i < ·),
      let d := lam.1 i - lam.1 j
      let k := j.val - i.val
      (qPochhammerInf q ((q.1 : ℂ) ^ d * (t.1 : ℂ) ^ k) *
        qPochhammerInf q ((q.1 : ℂ) ^ (d + 1) * (t.1 : ℂ) ^ k)) /
      (qPochhammerInf q ((q.1 : ℂ) ^ d * (t.1 : ℂ) ^ (k + 1)) *
        qPochhammerInf q ((q.1 : ℂ) ^ (d + 1) * (t.1 : ℂ) ^ (k - 1)))

end

end PathLaws.Macdonald
