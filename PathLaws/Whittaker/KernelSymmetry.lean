module

public import PathLaws.Whittaker.MellinBarnes

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.OCY

namespace PathLaws.Whittaker

noncomputable section

/-- Symmetry in the spectral row from Kozlowski's `definition fct Whittaker par Mellin-Barnes`. -/
theorem givental_spectral_perm (N : ℕ) (x a : TodaState N) (π : Equiv.Perm (Fin (N + 1))) :
    giventalIntegral N x (fun j => a (π j)) = giventalIntegral N x a := by
  cases N with
  | zero =>
      -- Every permutation of the one-element spectral row is trivial.
      have hfun : (fun j => a (π j)) = a := by
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst j
        have hπj : π 0 = 0 := Fin.eq_zero (π 0)
        rw [hπj]
      rw [hfun]
  | succ N =>
      let x' : TodaState N := Fin.init x
      let t : ℝ := x (Fin.last (N + 1))
      have hx : Fin.snoc x' t = x := Fin.snoc_init_self x
      -- The spectral trace and each Gamma product are permutation invariant.
      have hperm_trace : trace (fun j => a (π j)) = trace a := by
        unfold trace
        exact Fintype.sum_equiv π _ _ (fun j => rfl)
      have hperm_gamma (b : TodaState N) :
          gammaProduct 1 b (fun j => a (π j)) = gammaProduct 1 b a := by
        unfold gammaProduct
        apply Finset.prod_congr rfl
        intro i hi
        exact Fintype.prod_equiv π _ _ (fun j => rfl)
      have hintegrand :
          mellinBarnesIntegrand N x' t (fun j => a (π j)) 1 =
            mellinBarnesIntegrand N x' t a 1 := by
        funext b
        simp only [mellinBarnesIntegrand]
        rw [hperm_trace, hperm_gamma b]
      -- Apply the guarded recurrence to both rows and identify the integrands.
      obtain ⟨_, hperm⟩ :=
        giventalIntegral_succ_mellinBarnes N x' t (fun j => a (π j)) 1 zero_lt_one
      obtain ⟨_, ha⟩ := giventalIntegral_succ_mellinBarnes N x' t a 1 zero_lt_one
      rw [← hx]
      calc
        giventalIntegral (N + 1) (Fin.snoc x' t) (fun j => a (π j)) =
            ∫ b, mellinBarnesIntegrand N x' t (fun j => a (π j)) 1 b
              ∂sklyaninMeasure N := hperm
        _ = ∫ b, mellinBarnesIntegrand N x' t a 1 b ∂sklyaninMeasure N := by
              rw [hintegrand]
        _ = giventalIntegral (N + 1) (Fin.snoc x' t) a := ha.symm

end
end PathLaws.Whittaker
