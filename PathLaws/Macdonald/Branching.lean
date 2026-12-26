module

public import PathLaws.Macdonald.BranchingParts.Reduction
public import PathLaws.Macdonald.RestrictionAux
import all PathLaws.Macdonald.BranchingParts.FirstAction
import all PathLaws.Macdonald.BranchingParts.ShiftCoefficients
import all PathLaws.Macdonald.BranchingParts.RowSums

/-! Identification of the tableau sum with the monic Macdonald eigenbasis.
For the results cited from Macdonald VI in Borodin–Corwin, we derive the
vertical Pieri rule by a bordered determinant and use the same determinant
to prove the first difference equation by induction on rank. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial EigenbasisAux
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

-- Work on distinct nonzero coordinates, where the cleared operator agrees
-- with the rational formula and the last-coordinate factors can be cancelled.
private lemma tableau_first (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (lam : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℂ)
    (hx : Function.Injective x) (hx₀ : ∀ i, x i ≠ 0) :
    differenceAction (q.1 : ℂ) (t.1 : ℂ) 1 (tableauValue q t lam) x =
      firstSum q t lam * tableauValue q t lam x := by
  induction n with
  | zero =>
    -- Use the one-variable equation for the unique row.
    let L : QPartition 0 := ⟨lam, fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]⟩
    have he := (macdonaldDifferenceNumerator_eq_iff q t 1 _ _).mp
      ((macdonaldPPoly_monic_eigen_rank_one q t L).2 0) x hx hx₀
    rw [← C_mul', map_mul, eval_C] at he
    have hv : tableauValue q t lam = fun y => eval y (macdonaldPPoly 0 q t L) := by
      funext y
      exact dite_eq_left L.property
    rw [hv, show firstSum q t lam = _ from firstSum_eq q t L]
    exact he
  | succ n ih =>
    by_cases hl : Antitone lam
    · -- Split off the last variable and apply the first-shift comparison.
      let y := fun i : Fin (n + 1) => x i.castSucc
      let z := x (Fin.last (n + 1))
      have hy : Function.Injective y := hx.comp (Fin.castSucc_injective _)
      have hy₀ (i) : y i ≠ 0 := hx₀ i.castSucc
      have he : Fin.snoc y z = x := by
        funext i
        induction i using Fin.lastCases <;> simp [y, z]
      simpa only [he] using first_step q t ht lam hl y z hy₀ (hx₀ _)
        (fun i => hx.ne (Fin.castSucc_ne_last i)) (fun mu => ih mu y hy hy₀)
    · -- Invalid vertical increments have zero extension in both sums.
      simp [differenceAction, tableauValue, hl]

/-- The tableau polynomial of Borodin–Corwin `7.13'` is the monic Macdonald
eigenpolynomial in `MacSymFnSec` and `prop5`. -/
theorem macdonaldPPoly_monic_eigen (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) :
    IsMacdonaldMonic lam (macdonaldPPoly N q t lam) ∧
      IsMacdonaldEigenpolynomial q t lam (macdonaldPPoly N q t lam) := by
  -- The first equation for positive parameters determines the joint
  -- eigenpolynomial generically and extends by continuity to all t.
  refine (macdonaldPPoly_monic_eigen_iff_first N q lam).mpr (fun v hv => ?_) t
  apply (macdonaldDifferenceNumerator_eq_iff q v 1 _ _).mpr
  intro x hx hx₀
  rw [← C_mul', map_mul, eval_C, ← firstSum_eq]
  have he := tableau_first q v hv lam.val x hx hx₀
  have hval : tableauValue q v lam.val = fun y => eval y (macdonaldPPoly N q v lam) := by
    funext y
    exact dite_eq_left lam.property
  rw [hval] at he
  exact he

/-- The one-variable branching formula of Borodin–Corwin `7.13'` and `7.14'`
for any monic joint eigenbasis as characterized in `MacSymFnSec` and `prop5`. -/
theorem eval_macdonaldEigenbasis_branching (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition (N + 1)) (z : Fin (N + 2) → ℂ) (f : MvPolynomial (Fin (N + 2)) ℂ)
    (g : QPartition N → MvPolynomial (Fin (N + 1)) ℂ)
    (hf : IsMacdonaldMonic lam f ∧ IsMacdonaldEigenpolynomial q t lam f)
    (hg : ∀ mu, IsMacdonaldMonic mu (g mu) ∧ IsMacdonaldEigenpolynomial q t mu (g mu)) :
    eval z f =
      ∑ d ∈ range (partitionSize lam + 1),
        let rows := (partitionsOfSize N d).filter (fun mu => Interlaces mu.1 lam.1)
        ∑ mu ∈ rows.attach,
          eval (fun j => z j.castSucc) (g mu.1) *
            z (Fin.last (N + 1)) ^ (partitionSize lam - partitionSize mu.1) *
            macdonaldPsi q t mu.1.1 lam.1 (mem_filter.mp mu.2).2 := by
  -- Uniqueness identifies the two ranks in the tableau decomposition.
  have hf' := (existsUnique_macdonaldEigenpolynomial (N + 1) q t lam).unique hf
    (macdonaldPPoly_monic_eigen (N + 1) q t lam)
  have hg' (mu) := (existsUnique_macdonaldEigenpolynomial N q t mu).unique (hg mu)
    (macdonaldPPoly_monic_eigen N q t mu)
  simpa only [hf', hg'] using eval_macdonaldPPoly_branching N q t lam z


end

end PathLaws.Macdonald
