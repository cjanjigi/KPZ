module

public import KPZErgodicity.Proofs.RealizationTransfer.GreenActionLawCoreAux
public import KPZErgodicity.Main.Provider.RealizationTransfer.AdmissibleRealizationActionPreserving
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import HermiteSobolev.Symmetry.TestActions
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import Mathlib.Probability.HasLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal

universe u v

private theorem nullSigma_comap_le_of_equiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) :
    (nullSigma ν).comap e ≤ nullSigma μ := by
  rw [nullSigma, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨S, ⟨hS, hnull⟩, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨e.measurable hS, (he.measure_preimage hS.nullMeasurableSet).trans hnull⟩

private theorem noiseSigma_comap_of_equiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (W : GreensCDRP.SpaceTimeNoise Y) :
    (HermiteSobolev.noiseSigma ν W).comap e = HermiteSobolev.noiseSigma μ (fun f => W f ∘ e) := by
  -- Transport the measurable null generators in both directions.
  have hnull : (nullSigma ν).comap e = nullSigma μ := by
    refine le_antisymm (nullSigma_comap_le_of_equiv e he) ?_
    have h := MeasurableSpace.comap_mono (g := e) (nullSigma_comap_le_of_equiv e.symm (he.symm e))
    simpa only [MeasurableSpace.comap_comp, e.symm_comp_self, MeasurableSpace.comap_id] using h
  -- Each noise coordinate pulls back by precomposition with the same equivalence.
  simp only [HermiteSobolev.noiseSigma, MeasurableSpace.comap_sup,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, hnull]

private theorem stronglyMixing_conj {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) {f : Y → Y}
    (hf : IsStronglyMixing ν f) :
    IsStronglyMixing μ (e.symm ∘ f ∘ e) := by
  let g := e.symm ∘ f ∘ e
  let : IsProbabilityMeasure ν := hf.1
  have hg : MeasurePreserving g μ μ := (he.symm e).comp (hf.2.1.comp he)
  have hsemi : Function.Semiconj e g f := fun x => e.apply_symm_apply (f (e x))
  refine ⟨he.hasLaw.isProbabilityMeasure, hg, ?_⟩
  intro S T hS hT
  let S' := e.symm ⁻¹' S
  let T' := e.symm ⁻¹' T
  have hS' : MeasurableSet S' := e.symm.measurable hS
  have hT' : MeasurableSet T' := e.symm.measurable hT
  have hμS : μ S = ν S' := (he.symm e).measure_preimage hS.nullMeasurableSet |>.symm
  have hμT : μ T = ν T' := (he.symm e).measure_preimage hT.nullMeasurableSet |>.symm
  -- Conjugacy transports the iterated intersection as well as the marginals.
  have hμST (n : ℕ) : μ (S ∩ (g^[n]) ⁻¹' T) = ν (S' ∩ (f^[n]) ⁻¹' T') := by
    have hST := hS'.inter ((hf.2.1.measurable.iterate n) hT')
    rw [← he.measure_preimage hST.nullMeasurableSet]
    congr 1
    ext x
    simp only [S', T', Set.mem_preimage, Set.mem_inter_iff, e.symm_apply_apply,
      ← hsemi.iterate_right n x]
  rw [hμS, hμT]
  exact (hf.2.2 S' T' hS' hT').congr (fun n => (hμST n).symm)

-- Universe lifting only changes the presentation of the same ambient realization.
private noncomputable def uliftRealization {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) : AdmissibleRealization (ULift.{v} Ω) := by
  let : TopologicalSpace Ω := A.topology
  let e : ULift.{v} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  let H₀ : ULift.{v} Ω ≃ₜ Ω := Homeomorph.ulift
  let Q := A.probability.map e.symm
  let W := fun f => A.noise f ∘ e
  let liftAction : (Ω ≃ₜ Ω) →* (ULift.{v} Ω ≃ₜ ULift.{v} Ω) :=
    { toFun := fun g => (H₀.trans g).trans H₀.symm
      map_one' := by ext; rfl
      map_mul' := fun g h => by ext; rfl }
  let G := liftAction ∘ A.action
  have hdown : MeasurePreserving e Q A.probability := ⟨e.measurable, e.map_map_symm⟩
  refine ⟨inferInstance, Q, W, A.U, G, fun r s ω => ULift.ext (A.shift_add r s ω.down), ?_⟩
  obtain ⟨hpolish, hborel, hcomplete, hprob, hwhite, hpres, hcov, hF, hpresF, hshift, hshear⟩ :=
    A.hypotheses
  let : PolishSpace Ω := hpolish
  let : IsProbabilityMeasure A.probability := hprob
  have hgroup : symmetryGroup G = (symmetryGroup A.action).map liftAction := by
    simp only [symmetryGroup, MonoidHom.map_closure, G, Set.range_comp]
  -- The lifted space is homeomorphic and measure-isomorphic to the original space.
  refine ⟨Equiv.ulift.polishSpace_induced, ?_, ?_, hdown.hasLaw.isProbabilityMeasure,
    GreensCDRP.isWhiteNoise_comp_measurePreserving hdown hwhite, ?_, ?_, ?_⟩
  · rw [show borel (ULift.{v} Ω) = (borel Ω).comap ULift.down from borel_comap]
    exact (MeasurableSpace.comap_mono hborel).trans e.measurable.comap_le
  · rw [Measure.isComplete_iff]
    intro S hS
    change A.probability.map e.symm S = 0 at hS
    rw [MeasurableEquiv.map_apply] at hS
    exact e.symm.measurableSet_preimage.mp (hcomplete.out _ hS)
  · intro g hg
    rw [hgroup] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    exact (hdown.symm e).comp ((hpres g₀ hg₀).comp hdown)
  · intro q f
    exact hdown.quasiMeasurePreserving.ae (hcov q f)
  · -- The noise sigma-algebra and its trimmed measure use the same equivalence.
    let down : ULift.{v} Ω → Ω := ULift.down
    let up : Ω → ULift.{v} Ω := ULift.up
    let sigmas := (HermiteSobolev.noiseSigma A.probability A.noise, HermiteSobolev.noiseSigma Q W)
    have hnoise : sigmas.1.comap down = sigmas.2 := noiseSigma_comap_of_equiv e hdown A.noise
    have hQ : sigmas.2 ≤ (inferInstance : MeasurableSpace (ULift.{v} Ω)) :=
      hnoise ▸ (MeasurableSpace.comap_mono hF).trans e.measurable.comap_le
    let μF := A.probability.trim hF
    let νF := Q.trim hQ
    have hm : @Measurable (ULift.{v} Ω) Ω sigmas.2 sigmas.1 down := Measurable.of_comap_le hnoise.le
    have hmap (S : Set Ω) (hS : @MeasurableSet Ω sigmas.1 S) : νF (down ⁻¹' S) = μF S := by
      rw [trim_measurableSet_eq hQ (hm hS), trim_measurableSet_eq hF hS]
      exact hdown.measure_preimage (hF S hS).nullMeasurableSet
    have hminv : @Measurable Ω (ULift.{v} Ω) sigmas.1 sigmas.2 up := by
      apply Measurable.of_comap_le
      rw [← hnoise, MeasurableSpace.comap_comp, show down ∘ up = id from rfl,
        MeasurableSpace.comap_id]
    refine ⟨hQ, ?_⟩
    let : MeasurableSpace Ω := sigmas.1
    let : MeasurableSpace (ULift.{v} Ω) := sigmas.2
    let eF : ULift.{v} Ω ≃ᵐ Ω := ⟨Equiv.ulift, hm, hminv⟩
    have hdownF : MeasurePreserving eF νF μF := by
      refine ⟨eF.measurable, Measure.ext fun S hS => ?_⟩
      rw [Measure.map_apply eF.measurable hS]
      exact hmap S hS
    refine ⟨?_, fun s y h => stronglyMixing_conj eF hdownF (hshift s y h),
      fun s a h => stronglyMixing_conj eF hdownF (hshear s a h)⟩
    intro g hg
    rw [hgroup] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    exact (hdownF.symm eF).comp ((hpresF g₀ hg₀).comp hdownF)

private theorem uliftRealization_down_preserving {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) :
    MeasurePreserving ULift.down (uliftRealization.{u,v} A).probability A.probability :=
  ⟨MeasurableEquiv.ulift.measurable, MeasurableEquiv.ulift.map_map_symm⟩

private theorem green_pair_identDistrib_ulift {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : Measurable Z) (q : Symmetry) :
    let A₁ := uliftRealization.{u,v} A
    let Z₁ := Z ∘ ULift.down
    IdentDistrib (fun ω => (Z ω, Z (A.action q ω)))
      (fun ω => (Z₁ ω, Z₁ (A₁.action q ω))) A.probability A₁.probability := by
  dsimp only
  have hdown := uliftRealization_down_preserving.{u,v} A
  have hup := hdown.symm MeasurableEquiv.ulift
  -- The lifted action is conjugate to the given one, so both readouts agree after lifting.
  have hZ₁ := hZ.comp hdown.measurable
  have hpair := hZ₁.prodMk (hZ₁.comp ((uliftRealization.{u,v} A).action_preserving_provider q).measurable)
  exact (hup.hasLaw.identDistrib HasLaw.id).comp hpair

private theorem green_pair_identDistrib_of_factor {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    {ι : Inclusion} (P : CanonicalMeasure ι) (Z₀ : GreensCDRP.NormalizedGreenField HDual)
    (R : TestActions ι A.U) (q : Symmetry) {π : Ω → HDual}
    (hπ : @MeasurePreserving Ω HDual inferInstance (completedSigma P.1) π
      A.probability (completedMeasure P.1))
    (hgreen : Z =ᵐ[A.probability] Z₀ ∘ π)
    (haction : π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π)
    (hpair : Measurable[completedSigma P.1]
      (fun φ => (Z₀ φ, Z₀ (dualSymmetry R q φ)))) :
    @IdentDistrib Ω HDual _ inferInstance (completedSigma P.1) inferInstance
      (fun ω => (Z ω, Z (A.action q ω))) (fun φ => (Z₀ φ, Z₀ (dualSymmetry R q φ)))
      A.probability (completedMeasure P.1) := by
  let : MeasurableSpace HDual := completedSigma P.1
  let K := fun φ => (Z₀ φ, Z₀ (dualSymmetry R q φ))
  -- Pull back the Green equality through the probability-preserving ambient action.
  have hgreen_q := (A.action_preserving_provider q).quasiMeasurePreserving.ae_eq_comp hgreen
  -- Equivariance identifies the second coordinate on the same factor map.
  have heq : (fun ω => (Z ω, Z (A.action q ω))) =ᵐ[A.probability] K ∘ π := by
    filter_upwards [hgreen, hgreen_q, haction] with ω h₁ h₂ h₃
    exact Prod.ext h₁ (h₂.trans (congrArg Z₀ h₃))
  -- Push the paired readout forward along the completed canonical factor.
  have hlaw : IdentDistrib π id A.probability (completedMeasure P.1) :=
    hπ.hasLaw.identDistrib HasLaw.id
  exact (IdentDistrib.of_ae_eq (hpair.comp hπ.measurable).aemeasurable heq.symm).symm.trans
    (hlaw.comp hpair)

set_option linter.unusedVariables false in
/-- The CDRP Green field and its transform by a fixed action of `S9` have a
common law on the canonical dual of `sec:WNsetting`. This uses
`exists_canonical_noise_factor_provider` from KM-PROVE-RT-FACTOR-WIRE. -/
theorem green_action_joint_law_provider_of_deps
    (h_exists_canonical_noise_factor_provider :
      ∀ {Ω : Type (max u v)} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
          (Z : GreensCDRP.NormalizedGreenField Ω)
          (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
          (ι : Inclusion) (P : CanonicalMeasure ι) (W₀ : GreensCDRP.SpaceTimeNoise HDual)
          (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving Ω HDual inferInstance (completedSigma P.1) π
              A.probability (completedMeasure P.1) ∧
            (∀ f, A.noise f =ᵐ[A.probability] W₀ f ∘ π) ∧
            Z =ᵐ[A.probability] Z₀ ∘ π ∧
            ∀ (R : TestActions ι A.U) (q : Symmetry),
              π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π)
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField A'.probability A'.noise Z') (q : Symmetry) :
    IdentDistrib (fun ω => (Z ω, Z (A.action q ω)))
      (fun ω => (Z' ω, Z' (A'.action q ω))) A.probability A'.probability := by
  -- Choose one canonical noise and Green field for the two comparisons.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure P.1 := hμ.1
  obtain ⟨W₀, hW₀, hrecall⟩ := exists_white_noise_extension_provider ι P
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField HDual P.1 W₀ hW₀
  -- Identify both ambient L² actions and use the same canonical test maps.
  obtain ⟨a, ha, _⟩ := L2Actions.exists_unique
  let U : L2Actions := ⟨a, ha⟩
  obtain ⟨r, hr, _⟩ := exists_unique_test_actions_provider ι U
  let R : TestActions ι U := ⟨r, hr⟩
  have hU := l2_actions_eq U A.U
  have hU' := l2_actions_eq U A'.U
  let R₁ : TestActions ι A.U := ⟨r, hU ▸ hr⟩
  let R₂ : TestActions ι A'.U := ⟨r, hU' ▸ hr⟩
  -- The same dual symmetry gives a measurable pair on the completed canonical space.
  have hraw : Measurable (fun φ => (Z₀ φ, Z₀ (dualSymmetry R q φ))) :=
    hZ₀.1.prodMk (hZ₀.1.comp (dualSymmetry R q).continuous.measurable)
  have hpair : Measurable[completedSigma P.1] (fun φ => (Z₀ φ, Z₀ (dualSymmetry R q φ))) :=
    hraw.mono (fun _ hs => hs.nullMeasurableSet) le_rfl
  -- Lift both realizations to the common universe of the factor hypothesis.
  let A₁ := uliftRealization.{u,v} A
  let A₂ := uliftRealization.{v,u} A'
  have hZ₁ := GreensCDRP.isNormalizedGreenField_comp_measurePreserving
    (uliftRealization_down_preserving.{u,v} A) hZ
  have hZ₂ := GreensCDRP.isNormalizedGreenField_comp_measurePreserving
    (uliftRealization_down_preserving.{v,u} A') hZ'
  -- For the fixed q, use each factor's Green and action identities together.
  obtain ⟨π, hπ, _, hgreen, haction⟩ :=
    h_exists_canonical_noise_factor_provider A₁ (Z ∘ ULift.down) hZ₁ ι P W₀ hW₀ hrecall Z₀ hZ₀
  obtain ⟨π', hπ', _, hgreen', haction'⟩ :=
    h_exists_canonical_noise_factor_provider A₂ (Z' ∘ ULift.down) hZ₂ ι P W₀ hW₀ hrecall Z₀ hZ₀
  have hlaw := green_pair_identDistrib_of_factor A₁ (Z ∘ ULift.down) P Z₀ R₁ q
    hπ hgreen (haction R₁ q) hpair
  have hlaw' := green_pair_identDistrib_of_factor A₂ (Z' ∘ ULift.down) P Z₀ R₂ q
    hπ' hgreen' (haction' R₂ q) hpair
  -- Transport back along the lifts and compare the laws through the common pair.
  let : MeasurableSpace HDual := completedSigma P.1
  exact ((green_pair_identDistrib_ulift.{u,v} A Z hZ.1 q).trans hlaw).trans
    (((green_pair_identDistrib_ulift.{v,u} A' Z' hZ'.1 q).trans hlaw').symm)

end KPZErgodicity.RealizationTransfer.Proofs

end
