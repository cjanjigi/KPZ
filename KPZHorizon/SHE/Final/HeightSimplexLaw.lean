module

public import KPZHorizon.Frozen.FiniteLaw.MuPushforwardOnYSpace
public import KPZHorizon.Frozen.StateSpace.MeasurableSetYSpace
public import KPZHorizon.Frozen.SHE.InvariantHeight.IsBusedriftTuple
public import PathLaws.Frozen.KH.Queues.DIterateSimplexFormula
public import PathLaws.Frozen.KH.Queues.SimplexIntegralsOfLeftSlopes

/-! The script-D realization yields the finite Busemann drift tuple and its
ordered-simplex height formula. -/

@[expose] public section

open MeasureTheory Filter PathLaws.Queues

namespace KPZHorizon

/-- H `prop:KPZH_cons(ii)`, `thm:Busedrift` and `lem:pQalt`. The finite-law
recipe in Proposition `KPZH_cons(ii)` is the `is_mu` pushforward used by
`mu_pushforward_on_ySpace`; its ordered-simplex realization is given by
`d_iterate_simplex_formula` on each nontrivial prefix. -/
theorem exists_busedrift_simplex_realization
    (β : PositiveTemperature) {k : ℕ} (lam : OrderedDrifts k)
    (μ : Measure (Fin k → PinnedPath)) (hμ : is_mu β lam μ)
    (νY : Measure (Fin k → PinnedPath)) (hνY : is_nu lam νY) :
    ∃ F : (Fin k → PinnedPath) → (Fin k → PinnedPath), Measurable F ∧
      (∀ᵐ Y ∂νY, is_busedrift_tuple β Y (F Y)) ∧ Measure.map F νY = μ := by
  -- Restrict the input to the ordered-slope domain of the queue map.
  obtain ⟨ν, _, hν, F, hF, hFm, hlaw⟩ := mu_pushforward_on_ySpace β lam νY hνY
  let H := fun Y => (F Y).1
  have hHm : Measurable H := measurable_subtype_coe.comp hFm
  have hsub : MeasurableEmbedding (Subtype.val : ySpaceReal k → (Fin k → PinnedPath)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_ySpace k Set.univ MeasurableSet.univ)
  let F₀ : Fin k → PinnedPath := fun _ => ⟨0, rfl⟩
  -- Extend the measurable queue map from the ordered-slope subtype.
  obtain ⟨J, hJ, hJext⟩ := hsub.exists_measurable_extend hHm
    (fun _ => ⟨F₀⟩)
  refine ⟨J, hJ, ?_, ?_⟩
  · rw [← hν]
    rw [ae_iff, hsub.map_apply]
    apply ae_iff.mp
    apply Eventually.of_forall
    intro Y
    have he : J Y.1 = (F Y).1 := congrFun hJext Y
    rw [he, is_busedrift_tuple]
    intro i
    have hs := hF Y i
    refine ⟨?_, fun hi => ?_⟩
    · cases i with
      | mk n hn =>
        intro hn'
        change n = 0 at hn'
        subst n
        exact hs
    · obtain ⟨a, ha, haord⟩ := Y.2
      let b : Fin (i.1 + 1) → ℝ := fun j =>
        a ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩
      have hb : StrictMono b := fun _ _ hj => haord hj
      have hleft : ∀ j, has_left_slope (pathPrefix Y.1 i j) (b j) :=
        fun j => (ha ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩).2
      -- Ordered left slopes give the finite simplex integral required by lem:pQalt.
      have hI := simplex_integrals_of_left_slopes β i.1 (pathPrefix Y.1 i) b hleft hb
      obtain ⟨hIf, hformula⟩ := d_iterate_simplex_formula β i.1 hi (pathPrefix Y.1 i)
        ⟨(F Y).1 i, hs⟩ (fun y => (hI.2 y).2.1)
      exact ⟨hIf, hformula _ hs⟩
  · -- Push the queue law through the extension, which agrees on the support.
    rw [← hν, Measure.map_map hJ measurable_subtype_coe, (hlaw μ).mp hμ]
    exact congrArg (fun f => Measure.map f ν) hJext

end KPZHorizon

end
