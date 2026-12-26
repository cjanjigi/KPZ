module

public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPathLocallyHolder
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerExistsUnique
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

universe u

private theorem measurable_continuousMap_evaluation {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] :
    Measurable (fun p : C(X, ℝ) × X => p.1 p.2) := by
  have h : Measurable (fun p : X × C(X, ℝ) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun f => f.continuous)
      (fun x => ContinuousMap.measurable_eval x)
  exact h.comp measurable_swap

/-- The finite-mesh density is jointly measurable in the environment, terminal
position and mesh positions, as used in `harmonic`. -/
theorem measurable_genericPolymerMeshDensity (t : ℝ) (n : ℕ)
    (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Measurable (fun p : (AppendixCExtension.Gamma × ℝ) × (Fin n → ℝ) =>
      genericPolymerMeshDensity p.1.1 t p.1.2 n τ hτ p.2) := by
  classical
  unfold genericPolymerMeshDensity genericPolymerDensity genericRecoveryIntegrand
    genericGreen genericCocycle
  -- The mesh positions are coordinate projections with the terminal position appended.
  have hs (i : Fin (n + 1)) : Measurable (fun p : (AppendixCExtension.Gamma × ℝ) × (Fin n → ℝ) => Fin.snoc (α := fun _ => ℝ) p.2 p.1.2 i) := by
    refine Fin.lastCases ?_ ?_ i
    · simpa only [Fin.snoc_last, Function.comp_def] using (measurable_snd.comp measurable_fst : Measurable (fun p : (AppendixCExtension.Gamma × ℝ) × (Fin n → ℝ) => p.1.2))
    · intro j
      simpa only [Fin.snoc_castSucc, Function.comp_def] using ((measurable_pi_apply j).comp measurable_snd : Measurable (fun p : (AppendixCExtension.Gamma × ℝ) × (Fin n → ℝ) => p.2 j))
  -- Each factor evaluates the Green field and the cocycle at successive mesh points.
  apply Finset.measurable_prod
  intro i hi
  have ha := hs i.castSucc
  have hb := hs i.succ
  apply Measurable.mul
  · exact measurable_continuousMap_evaluation.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_const.prodMk (ha.prodMk (measurable_const.prodMk hb))).subtype_mk))
  · apply Measurable.exp
    exact measurable_continuousMap_evaluation.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_const.prodMk (hb.prodMk (measurable_const.prodMk ha))))

/-- The finite-mesh measures vary measurably with the environment and terminal
position, as used in `harmonic`. -/
theorem measurable_genericPolymerMeshMeasure (t : ℝ) (n : ℕ)
    (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Measurable (fun p : AppendixCExtension.Gamma × ℝ =>
      volume.withDensity (fun u : Fin n → ℝ =>
        ENNReal.ofReal (genericPolymerMeshDensity p.1 t p.2 n τ hτ u))) := by
  -- Apply the parameterized with-density measurability theorem to the mesh density.
  exact MeasureTheory.measurable_withDensity
    (μ := volume)
    (f := fun p : AppendixCExtension.Gamma × ℝ => fun u : Fin n → ℝ =>
      ENNReal.ofReal (genericPolymerMeshDensity p.1 t p.2 n τ hτ u))
    (ENNReal.measurable_ofReal.comp (measurable_genericPolymerMeshDensity t n τ hτ))

private theorem measurable_genericPolymerMeshMarginal
    {E : Set AppendixCExtension.Gamma} (Q : E → GenericPolymerFamily) (t : ℝ)
    (hQ : ∀ p : E × ℝ, is_generic_polymer p.1.1 t p.2 (Q p.1 t p.2))
    (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (hlast : (τ (Fin.last n)).1 = t) :
    Measurable (fun p : E × ℝ =>
      (Q p.1 t p.2).toMeasure.map (fun X => fun i : Fin n => X (τ i.castSucc))) := by
  let densityLaw : AppendixCExtension.Gamma × ℝ → Measure (Fin n → ℝ) :=
    fun p => volume.withDensity (fun u =>
      ENNReal.ofReal (genericPolymerMeshDensity p.1 t p.2 n τ hτ u))
  let ι : E × ℝ → AppendixCExtension.Gamma × ℝ := fun p => (p.1.1, p.2)
  have hι : Measurable ι :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  -- The frozen mesh identity gives the density law at each point of the subtype.
  have hmesh : (fun p : E × ℝ =>
      (Q p.1 t p.2).toMeasure.map (fun X => fun i : Fin n => X (τ i.castSucc))) =
      densityLaw ∘ ι := funext fun p => (hQ p).2 n τ hτ hlast
  rw [hmesh]
  exact (measurable_genericPolymerMeshMeasure t n τ hτ).comp hι

private abbrev EarlierRational (t : ℝ) := {q : ℚ // (q : ℝ) < t}

private def earlierRationalTime {t : ℝ} (q : EarlierRational t) : Set.Iic t :=
  ⟨(q.1 : ℝ), q.2.le⟩

private def earlierRationalEvaluations (t : ℝ) (X : BackwardPolymerPath t)
    (q : EarlierRational t) : ℝ :=
  X (earlierRationalTime q)

private theorem backwardPolymerPath_measurableSpace (t : ℝ) :
    (inferInstance : MeasurableSpace (BackwardPolymerPath t)) =
      (MeasurableSpace.pi : MeasurableSpace (EarlierRational t → ℝ)).comap
        (earlierRationalEvaluations t) := by
  let : LocallyCompactSpace (Set.Iic t) := isClosed_Iic.locallyCompactSpace
  have heval : Measurable (earlierRationalEvaluations t) :=
    Measurable.of_eval fun q => ContinuousMap.measurable_eval (earlierRationalTime q)
  let m := (MeasurableSpace.pi : MeasurableSpace (EarlierRational t → ℝ)).comap
    (earlierRationalEvaluations t)
  change (ContinuousMap.measurableSpace : MeasurableSpace (BackwardPolymerPath t)) = m
  refine le_antisymm ?_ heval.comap_le
  -- Approximate every time from below by rational times strictly before the endpoint.
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  refine iSup_le fun x => measurable_iff_comap_le.mp ?_
  obtain ⟨q, _, hq, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto x.1
  let r (n : ℕ) : EarlierRational t := ⟨q n, (hq n).trans_le x.2⟩
  have hr : Tendsto (fun n => earlierRationalTime (r n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hlim
  let : MeasurableSpace (BackwardPolymerPath t) := m
  have hm : Measurable (earlierRationalEvaluations t) := comap_measurable _
  apply measurable_of_tendsto_metrizable
    (f := fun n (X : BackwardPolymerPath t) => X (earlierRationalTime (r n)))
  · intro n
    exact (measurable_pi_apply (r n)).comp hm
  · exact tendsto_pi_nhds.mpr fun X => X.continuous.continuousAt.tendsto.comp hr

private theorem measurable_genericPolymerCylinder
    {E : Set AppendixCExtension.Gamma} (Q : E → GenericPolymerFamily) (t : ℝ)
    (hQ : ∀ p : E × ℝ, is_generic_polymer p.1.1 t p.2 (Q p.1 t p.2))
    (F : Finset (EarlierRational t)) {S : Set (F → ℝ)} (hS : MeasurableSet S) :
    Measurable (fun p : E × ℝ =>
      (Q p.1 t p.2).toMeasure (earlierRationalEvaluations t ⁻¹' cylinder F S)) := by
  -- Sort the observed times and append the terminal time to obtain a strict mesh.
  let e : Fin F.card ≃o F := F.orderIsoOfFin rfl
  let u : Fin F.card → Set.Iic t := fun i => earlierRationalTime (e i).1
  let τ : Fin (F.card + 1) → Set.Iic t := Fin.snoc u ⟨t, le_rfl⟩
  have hu : StrictMono u := fun i j hij =>
    Rat.cast_lt.mpr (show (e i).1.1 < (e j).1.1 from e.strictMono hij)
  have hτ : StrictMono τ := by
    intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases (fun hij => (lt_irrefl _ hij).elim) (fun i _ => ?_) i
      simpa only [τ, Fin.snoc_castSucc, Fin.snoc_last] using
        (show u i < (⟨t, le_rfl⟩ : Set.Iic t) from (e i).1.2)
    · refine Fin.lastCases (fun hij => (not_lt_of_ge (Fin.le_last _) hij).elim) (fun i hij => ?_) i
      simpa only [τ, Fin.snoc_castSucc] using hu (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hlast : (τ (Fin.last F.card)).1 = t := by simp only [τ, Fin.snoc_last]
  -- Pull the cylinder base back along the inverse reindexing of mesh coordinates.
  let v : (Fin F.card → ℝ) → (F → ℝ) := fun w i => w (e.symm i)
  have hv : Measurable v := Measurable.of_eval fun i => measurable_pi_apply (e.symm i)
  let ev : BackwardPolymerPath t → (Fin F.card → ℝ) := fun X i => X (τ i.castSucc)
  have hev : Measurable ev := Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hpreimage : ev ⁻¹' (v ⁻¹' S) = earlierRationalEvaluations t ⁻¹' cylinder F S := by
    have hindex (X : BackwardPolymerPath t) :
        v (ev X) = F.restrict (earlierRationalEvaluations t X) := by
      funext i
      simp only [v, ev, τ, Fin.snoc_castSucc, u, e.apply_symm_apply,
        Finset.restrict_def, earlierRationalEvaluations]
    ext X
    change v (ev X) ∈ S ↔ F.restrict (earlierRationalEvaluations t X) ∈ S
    rw [hindex]
  -- Evaluate the measurable mesh marginal on that pulled-back base.
  have hm : Measurable (fun p : E × ℝ => (Q p.1 t p.2).toMeasure.map ev) :=
    measurable_genericPolymerMeshMarginal Q t hQ F.card τ hτ hlast
  have hmass := (Measure.measurable_coe (hv hS)).comp hm
  simpa only [Function.comp_def, Measure.map_apply hev (hv hS), hpreimage] using hmass

private theorem measurable_genericWholeLaw
    {E : Set AppendixCExtension.Gamma} (Q : E → GenericPolymerFamily)
    (hQ : ∀ γ : E, is_generic_polymer_family γ.1 (Q γ)) (t : ℝ) :
    Measurable (fun p : E × ℝ => genericWholeLaw t (Q p.1 t p.2)) := by
  classical
  -- The rational cylinders are a π-system generating the backward path Borel field.
  let C := measurableCylinders (fun _ : EarlierRational t => ℝ)
  let e := earlierRationalEvaluations t
  have hgen : (inferInstance : MeasurableSpace (BackwardPolymerPath t)) =
      MeasurableSpace.generateFrom (Set.preimage e '' C) := by
    rw [backwardPolymerPath_measurableSpace t, ← generateFrom_measurableCylinders,
      MeasurableSpace.comap_generateFrom]
  have hpi : IsPiSystem (Set.preimage e '' C) := isPiSystem_measurableCylinders.comap e
  -- Extend measurable cylinder probabilities to all Borel sets of backward paths.
  have hback : Measurable (fun p : E × ℝ => (Q p.1 t p.2).toMeasure) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hpi
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨F, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
    exact measurable_genericPolymerCylinder Q t (fun p => hQ p.1 t p.2) F hS
  -- Extend each path constantly after the endpoint and push its law forward.
  have hwhole : Measurable (genericWholePath t) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    exact ContinuousMap.measurable_eval (⟨min r t, min_le_right r t⟩ : Set.Iic t)
  exact ((Measure.measurable_map _ hwhole).comp hback).subtype_mk

set_option linter.unusedVariables false in
/-- The generic backward polymer laws form a measurable family on a conull
environment set, as used in `harmonic` and `la-pm`. This assumes the frozen
`generic_polymer_exists_unique` from `KM-PROVE-MAIN-GENERIC-EXISTS`. -/
theorem exists_measurable_generic_polymer_family_of_deps
    (h_generic_polymer_exists_unique :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
        ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
          (∃! Q : GenericPolymerFamily, is_generic_polymer_family γ Q) ∧
          (∀ (r s : ℝ) (hrs : r < s) (x : ℝ),
            Integrable (fun z => genericPolymerDensity γ r s hrs z x) volume ∧
            (∫ z, genericPolymerDensity γ r s hrs z x) = 1) ∧
          ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
            ∀ (t y : ℝ) (α : ℝ≥0), 0 < α → α < 1 / 2 →
              ∀ᵐ X ∂(Q t y).toMeasure, backward_path_locally_holder t α X)
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ (E : Set AppendixCExtension.Gamma), MeasurableSet E ∧ ν E = 1 ∧
      ∃ Q : E → GenericPolymerFamily,
        (∀ γ : E, is_generic_polymer_family γ.1 (Q γ)) ∧
        ∀ t : ℝ, Measurable (fun p : E × ℝ => genericWholeLaw t (Q p.1 t p.2)) := by
  -- Choose the characterized family at every point of the same conull event.
  obtain ⟨E, hE, hνE, h⟩ := h_generic_polymer_exists_unique M P hP ν hν
  have hex (γ : E) : ∃ Q : GenericPolymerFamily, is_generic_polymer_family γ.1 Q :=
    (h γ.1 γ.2).1.exists
  let Q : E → GenericPolymerFamily := fun γ => (hex γ).choose
  have hQ (γ : E) : is_generic_polymer_family γ.1 (Q γ) := (hex γ).choose_spec
  exact ⟨E, hE, hνE, Q, hQ, measurable_genericWholeLaw Q hQ⟩

/-- The generic backward polymer laws form a measurable family on a
conull environment set, as used in `harmonic` and `la-pm`. -/
theorem exists_measurable_generic_polymer_family
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ (E : Set AppendixCExtension.Gamma), MeasurableSet E ∧ ν E = 1 ∧
      ∃ Q : E → GenericPolymerFamily,
        (∀ γ : E, is_generic_polymer_family γ.1 (Q γ)) ∧
        ∀ t : ℝ, Measurable (fun p : E × ℝ => genericWholeLaw t (Q p.1 t p.2)) := by
  exact exists_measurable_generic_polymer_family_of_deps
    generic_polymer_exists_unique_provider M P hP ν hν

end KPZErgodicity
