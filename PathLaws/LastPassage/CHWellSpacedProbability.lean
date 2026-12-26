module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
namespace PathLaws.DL

/-- The internal two-cut probability inequality in Corwin–Hammond Lemma 5.8:
two good-gap tests each losing at most `p / 4` leave positive mass inside the
common rising event, uniformly below the smaller gap scale. -/
theorem ch_two_cut_well_spaced_probability {n : ℕ} {T : ℝ}
    (μ : Measure (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)))
    [IsProbabilityMeasure μ]
    (sL sR : Icc (0 : ℝ) T) (bL bR : ℝ)
    {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) :
    let P := Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)
    let H : Set P :=
      {B | bL < B (Fin.last n) sL ∧ bR < B (Fin.last n) sR}
    let G := fun (s : Icc (0 : ℝ) T) (u : ℝ) =>
      {B : P | ∀ j : Fin n, u < B j.castSucc s - B j.succ s}
    p ≤ μ.real H →
    1 - p / 4 < μ.real (G sL δ) →
    1 - p / 4 < μ.real (G sR δ) →
    0 < min δ (p / 2) ∧
      ∀ ε : ℝ, ε < min δ (p / 2) →
        ε < μ.real ((H ∩ G sL ε) ∩ G sR ε) := by
  let P := Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)
  let H : Set P := {x | bL < x (Fin.last n) sL ∧ bR < x (Fin.last n) sR}
  let G (s : Icc (0 : ℝ) T) (u : ℝ) : Set P :=
    {x | ∀ j : Fin n, u < x j.castSucc s - x j.succ s}
  change p ≤ μ.real H →
    1 - p / 4 < μ.real (G sL δ) →
    1 - p / 4 < μ.real (G sR δ) →
    0 < min δ (p / 2) ∧
      ∀ ε : ℝ, ε < min δ (p / 2) → ε < μ.real ((H ∩ G sL ε) ∩ G sR ε)
  intro hH hL hR
  -- Each gap test is an indexed intersection of measurable evaluation tests.
  have hEval (i : Fin (n + 1)) (s : Icc (0 : ℝ) T) :
      Measurable (fun x : P => x i s) :=
    (ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)
  have hG (s : Icc (0 : ℝ) T) (u : ℝ) : MeasurableSet (G s u) := by
    have heq : G s u = ⋂ j : Fin n, {x : P | u < x j.castSucc s - x j.succ s} := by
      ext x
      simp only [G, mem_ofPred_eq, mem_iInter]
    rw [heq]
    refine MeasurableSet.iInter fun j => ?_
    exact measurableSet_lt measurable_const ((hEval j.castSucc s).sub (hEval j.succ s))
  -- Each bad gap event loses less than p / 4 under the common law.
  have huniv : μ.real (univ : Set P) = 1 := by simp [Measure.real]
  have hbad (s : Icc (0 : ℝ) T) (hs : 1 - p / 4 < μ.real (G s δ)) :
      μ.real (G s δ)ᶜ < p / 4 := by
    have htotal := measureReal_add_measureReal_compl (μ := μ) (hG s δ)
    rw [huniv] at htotal
    linarith
  let A := G sL δ ∩ G sR δ
  -- A failure at either cut belongs to the union of the two bad events.
  have hbadBoth : μ.real Aᶜ < p / 2 := by
    change μ.real (G sL δ ∩ G sR δ)ᶜ < p / 2
    rw [compl_inter]
    have hunion := measureReal_union_le (μ := μ) (G sL δ)ᶜ (G sR δ)ᶜ
    linarith [hbad sL hL, hbad sR hR]
  -- Subtract the mass lost from the rising event when imposing both gaps.
  have hpartition :=
    measureReal_inter_add_sdiff (μ := μ) (s := H) ((hG sL δ).inter (hG sR δ))
  have hloss : μ.real (H \ A) ≤ μ.real Aᶜ :=
    measureReal_mono (fun _ hx => hx.2)
  have hmass : p / 2 < μ.real (H ∩ A) := by
    change μ.real (H ∩ A) + μ.real (H \ A) = μ.real H at hpartition
    linarith
  refine ⟨lt_min hδ (half_pos hp), ?_⟩
  intro ε hε
  -- Lowering the threshold preserves both gap tests and the height event.
  have hεδ := lt_of_lt_of_le hε (min_le_left δ (p / 2))
  have hsubset : H ∩ A ⊆ (H ∩ G sL ε) ∩ G sR ε := by
    intro x hx
    exact ⟨⟨hx.1, fun j => hεδ.trans (hx.2.1 j)⟩, fun j => hεδ.trans (hx.2.2 j)⟩
  exact ((hε.trans_le (min_le_right δ (p / 2))).trans hmass).trans_le
    (measureReal_mono hsubset)

end PathLaws.DL
