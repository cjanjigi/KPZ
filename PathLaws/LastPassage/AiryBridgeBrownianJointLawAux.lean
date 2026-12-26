module

public import PathLaws.LastPassage.AiryBridgeBrownianDecomposition
public import PathLaws.LastPassage.AiryBridgeGridMixture
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.CategoryTheory.Countable

/-! The joint legal-grid sampler and same-row decomposition of DOV T:airy-lp, Step 1. -/

@[expose] public section

namespace PathLaws.LastPassage.AiryBridgeBrownianDecomposition

open MeasureTheory ProbabilityTheory Set PathLaws PathLaws.DL PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage.AiryBridgeGraph PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.LastPassage.AiryBridgeRepresentationLaw PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
open PathLaws.LastPassage.AiryBridgeGridMixture
open scoped NNReal ENNReal

noncomputable section

/-- DOV T:airy-lp, Step 1: Wiener path rows. -/
abbrev Rows (n : ℕ) := Fin n → C(ℝ≥0, ℝ)
/-- DOV T:airy-lp, Step 1: bridge path rows. -/
abbrev Bridges (n : ℕ) (t : ℝ) := Fin n → C(Icc (0 : ℝ) t, ℝ)
/-- DOV T:airy-lp, Step 1: the product Wiener law on rows. -/
abbrev wienerRows (n : ℕ) : Measure (Rows n) :=
  Measure.pi (fun _ : Fin n => standardWienerPathLaw.toMeasure)

/-- DOV T:airy-lp, Step 1: the nonnegative mesh duration. -/
abbrev durationNN (t : ℝ) (ht : 0 < t) (ℓ : ℕ) : ℝ≥0 :=
  ⟨t / ℓ, by positivity⟩

/-- DOV T:airy-lp, Step 1: a positive mesh count gives a positive duration. -/
theorem durationNN_pos (t : ℝ) (ht : 0 < t) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (0 : ℝ) < durationNN t ht ℓ := by
  change 0 < t / (ℓ : ℝ)
  positivity

/-- DOV T:airy-lp, Step 1: the component-indexed path family. -/
abbrev Components {n ℓ : ℕ} (t : ℝ) (a : Vertex n ℓ → Vertex n ℓ → Bool) :=
  ∀ v : ComponentLabel a, Fin (componentRows a v.1).card → C(Icc (0 : ℝ) (t / ℓ), ℝ)

/-- DOV T:airy-lp, Step 1: endpoint-compatible component samples. -/
abbrev Endpoints {n ℓ : ℕ} {δ : ℝ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool)
    (x : LegalFiber δ a) :=
  ↥(endpointSamples (durationNN t ht ℓ) (durationNN_pos t ht hℓ) a x)

/-- DOV T:airy-lp, Step 1: a map on the component while retaining rows. -/
abbrev withRows {α β : Type*} (n : ℕ) (f : α → β) := Prod.map (id : Rows n → _) f

/-- DOV T:airy-lp, Step 1: the singleton-component construction is measurable. -/
theorem measurable_singletonComponents {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Measurable (fun p : LegalFiber δ a × Rows n => singletonComponents t ht hℓ p.1 p.2) := by
  -- At a fixed elapsed time, the chord and both Wiener increments are measurable evaluations.
  refine Measurable.of_eval fun v => Measurable.of_eval fun j =>
    ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  simp_rw [singletonComponents_apply]
  have hx (r : Fin (ℓ + 1)) :
      Measurable (fun p : LegalFiber δ a × Rows n => p.1.1 v.1.1.1 r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply v.1.1.1).comp
      (measurable_subtype_coe.comp measurable_fst))
  have hw (s : ℝ≥0) :
      Measurable (fun p : LegalFiber δ a × Rows n => p.2 v.1.1.1 s) :=
    (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply v.1.1.1).comp measurable_snd)
  exact ((hw _ |>.sub (hw _)).sub ((hw _ |>.sub (hw _)).const_mul _)).const_mul _ |>.add
    ((hx _).add ((hx _ |>.sub (hx _)).const_mul _))

/-- DOV T:airy-lp, Step 1: the joint component law is measurable in the endpoints. -/
theorem measurable_jointComponentLaw {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Measurable (jointComponentLaw (δ := δ) (a := a) t ht hℓ) := by
  classical
  let D (v : ComponentLabel a) := Fin (componentRows a v.1).card → C(Icc (0 : ℝ) (t / ℓ), ℝ)
  let N := {v : ComponentLabel a // ¬ SingletonComponent v}
  let e := MeasurableEquiv.piEquivPiSubtypeProd D SingletonComponent
  let μ (v : N) (x : LegalFiber δ a) := varianceTwoBridgeLaw (durationNN t ht ℓ)
    (durationNN_pos t ht hℓ) (componentEndpointPair a v.1.1 x).1 (componentEndpointPair a v.1.1 x).2
  let (v : N) (x : LegalFiber δ a) : IsProbabilityMeasure (μ v x) :=
    varianceTwoBridgeLaw_isProbability _ _ _ _
  let η : Kernel (LegalFiber δ a) (∀ v : N, D v.1) :=
    ⟨fun x => Measure.pi (fun v => μ v x), measurable_finite_probability_product μ
      (fun v => measurable_componentVarianceTwoBridgeLaw _ _ a v.1.1)⟩
  let : IsMarkovKernel η := ⟨fun x => by
    change IsProbabilityMeasure (Measure.pi (fun v : N => μ v x))
    infer_instance⟩
  let κ := (Kernel.const (LegalFiber δ a) (wienerRows n)).prod η
  let f (p : LegalFiber δ a × (Rows n × (∀ v : N, D v.1))) :=
    (p.2.1, e.symm (singletonComponents t ht hℓ p.1 p.2.1, p.2.2))
  have hw : Measurable (fun (p : LegalFiber δ a × (Rows n × (∀ v : N, D v.1))) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hf : Measurable f := hw.prodMk (e.symm.measurable.comp
    (((measurable_singletonComponents t ht hℓ).comp (measurable_fst.prodMk hw)).prodMk
      (measurable_snd.comp measurable_snd)))
  -- The preimage in the product of observations and samples is jointly measurable.
  apply Measure.measurable_of_measurable_coe
  intro U hU
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ) (hf hU)
  convert hm using 1
  funext x
  have hfx : Measurable (fun p => f (x, p)) := hf.comp measurable_prodMk_left
  change _ = κ x ((fun p => f (x, p)) ⁻¹' U)
  rw [← Measure.map_apply hfx hU, Kernel.prod_apply, Kernel.const_apply]
  rfl

/-- DOV T:airy-lp, Step 1: the joint law restricted to compatible endpoints. -/
abbrev endpointJoint {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    Measure (Rows n × Endpoints t ht hℓ a x) :=
  (jointComponentLaw t ht hℓ x).comap (withRows n Subtype.val)

/-- DOV T:airy-lp, Step 1: the joint law after concatenating compatible components. -/
abbrev concatenatedJoint {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    Measure (Rows n × Bridges n t) :=
  (endpointJoint t ht hℓ x).map (withRows n (endpointConcatenation t ht hℓ a x))

/-- DOV T:airy-lp, Step 1: retaining the rows and including endpoint-compatible samples is a measurable embedding. -/
theorem endpointJoint_embedding {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    MeasurableEmbedding (withRows n (Subtype.val : Endpoints t ht hℓ a x → _)) :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe
    (measurableSet_endpointSamples _ _ a x))

/-- DOV T:airy-lp, Step 1: including endpoint-compatible samples recovers the joint component law. -/
theorem map_endpointJoint {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    (endpointJoint t ht hℓ x).map (withRows n Subtype.val) = jointComponentLaw t ht hℓ x := by
  have hB := (jointComponentLaw_marginals t ht hℓ x).2
  have he : ∀ᵐ X ∂(jointComponentLaw t ht hℓ x).map Prod.snd,
      X ∈ endpointSamples (durationNN t ht ℓ) (durationNN_pos t ht hℓ) a x :=
    hB.symm ▸ ae_assignRows_endpoints _ _ a x
  -- Endpoint compatibility has full mass by the component marginal.
  have h := ae_of_ae_map measurable_snd.aemeasurable he
  erw [(endpointJoint_embedding t ht hℓ x).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [h] with p hp
  exact ⟨(p.1, ⟨p.2, hp⟩), Prod.eta p⟩

end

end PathLaws.LastPassage.AiryBridgeBrownianDecomposition
