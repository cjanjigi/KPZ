module

public import PathLaws.Provider.KS.Spaces.Instances
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import PathLaws.Frozen.KS.ProjectedFeller.HeightTuple
public import PathLaws.Frozen.KS.ProjectedFeller.Shift
public import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamples
public import PathLaws.Provider.KS.ProjectedFeller.SampleHasEvolution
public import PathLaws.Frozen.KS.ProjectedFeller.Evolve
public import PathLaws.Frozen.KS.ProjectedFeller.ProjectedEvolution
public import GreensCDRP.Analysis.HeatMeasurable
public import GreensCDRP.MeasureTheory.ContinuousMapEvaluation
public import GreensCDRP.Topology.Provider.CKPZTopologyEq
public import PathLaws.Provider.KS.Spaces.XBorelAux
public import PathLaws.Provider.KS.ProjectedFeller.Instances

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

private theorem continuous_height_readout :
    Continuous (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  apply continuous_iff_le_induced.mpr
  change ckpzTopology ≤ _
  rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

private theorem measurable_height_of_eval {α : Type*} [MeasurableSpace α]
    {F : α → ↥ckpz} (hF : ∀ x, Measurable (fun a => (F a).1 x)) : Measurable F := by
  have hJi : Function.Injective (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    fun _ _ h => Subtype.ext (funext fun x => congrArg (fun f : C(ℝ, ℝ) => f x) h)
  exact (continuous_height_readout.measurableEmbedding hJi).measurable_comp_iff.mp
    (ContinuousMap.measurable_iff_eval.mpr hF)

private theorem measurable_physicalEvolution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : NormalizedGreenField Ω) (hZ : Measurable Z) :
    Measurable (fun p : (↥ckpz × {st : ℝ × ℝ // st.1 ≤ st.2}) × physicalSamples P Z =>
      physicalEvolution (Z p.2.1) (sample_has_evolution_provider p.2) p.1) := by
  classical
  let A := (↥ckpz × {st : ℝ × ℝ // st.1 ≤ st.2}) × physicalSamples P Z
  let start : A → ℝ := fun p => (Prod.fst p).2.1.1
  let stop : A → ℝ := fun p => (Prod.fst p).2.1.2
  let initial : A → ↥ckpz := fun p => (Prod.fst p).1
  have hstart : Measurable start :=
    measurable_fst.comp (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
  have hstop : Measurable stop :=
    measurable_snd.comp (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
  have hinitial : Measurable initial := measurable_fst.comp measurable_fst
  let : LocallyCompactSpace ↥timeOrderedQuadruples := isClosed_orderedQuad.locallyCompactSpace
  apply measurable_height_of_eval
  intro x
  let q : A × ℝ → ↥timeOrderedQuadruples × ℝ := fun p =>
    (⟨(start p.1, p.2, stop p.1, x), (Prod.fst p.1).2.2⟩, 1)
  have hq : Measurable q :=
    (Measurable.subtype_mk ((hstart.comp measurable_fst).prodMk
      (measurable_snd.prodMk ((hstop.comp measurable_fst).prodMk measurable_const)))).prodMk
      measurable_const
  have hheat : Measurable (fun p : A × ℝ => heat (stop p.1 - start p.1) (x - p.2)) :=
    measurable_heat.comp (((hstop.sub hstart).comp measurable_fst).prodMk
      (measurable_const.sub measurable_snd))
  have hz : Measurable (fun p : A × ℝ => Z (Prod.snd p.1).1 (q p)) :=
    continuous_eval.measurable.comp
      ((hZ.comp (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))).prodMk hq)
  have he : Measurable (fun p : A × ℝ => Real.exp ((initial p.1).1 p.2)) :=
    Real.measurable_exp.comp (continuous_eval.measurable.comp
      ((continuous_height_readout.measurable.comp (hinitial.comp measurable_fst)).prodMk
        measurable_snd))
  have hlog := Real.measurable_log.comp
    (((hheat.mul hz).mul he).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hformula :
      (fun p : A => (physicalEvolution (Z (Prod.snd p).1)
        (sample_has_evolution_provider (Prod.snd p)) (Prod.fst p)).1 x) =
      fun p => if start p < stop p then
        Real.log (∫ y, heat (stop p - start p) (x - y) * Z (Prod.snd p).1 (q (p, y)) *
          Real.exp ((initial p).1 y))
      else (initial p).1 x := by
    funext p
    by_cases hs : p.1.2.1.1 < p.1.2.1.2
    · rw [ite_eq_left (show start p < stop p from hs)]
      simp only [physicalEvolution, dite_eq_left hs]
      rfl
    · rw [ite_eq_right (show ¬ start p < stop p from hs)]
      simp only [physicalEvolution, dite_eq_right hs, initial]
  rw [hformula]
  exact hlog.ite (measurableSet_lt hstart hstop) ((continuous_height_eval x).measurable.comp hinitial)

/-- The shared-driver transition is jointly measurable in time, initial height and
the Green sample, Proposition 2.1, `prop:projected-feller`, with KS-E9.
Proof outline: at each spatial evaluation use the measurable Green integrand and
integration in the source coordinate. Recover Borel measurability of the profile by
the injective compact-open readout, then apply the continuous projection coordinatewise. -/
theorem projectedEvolution_measurable_provider
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) (hZ : Measurable Z) (hgc : Continuous g) :
    Measurable (fun p : (HeightTuple N × {st : ℝ × ℝ // st.1 ≤ st.2}) × physicalSamples P Z =>
      projectedEvolution D g hD hg P Z p.2 p.1.2 p.1.1) := by
  have hm : Measurable (fun p : (HeightTuple N × {st : ℝ × ℝ // st.1 ≤ st.2}) ×
      physicalSamples P Z => evolve p.2 p.1.2 p.1.1) := by
    apply Measurable.of_eval
    intro i
    let input := fun p : (HeightTuple N × {st : ℝ × ℝ // st.1 ≤ st.2}) ×
        physicalSamples P Z => ((p.1.1 i, p.1.2), p.2)
    have hi : Measurable input :=
      ((((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact (measurable_physicalEvolution P Z hZ).comp hi
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply measurable_height_of_eval
  intro x
  exact (((continuous_height_eval x).measurable.comp (measurable_pi_apply i)).comp hm).add
    (((measurable_pi_apply i).comp (hgc.measurable.comp hm)).neg)

end ProjectedFeller
end PathLaws.KS
end
