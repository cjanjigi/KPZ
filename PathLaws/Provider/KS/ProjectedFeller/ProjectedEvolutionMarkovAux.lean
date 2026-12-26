module

public import PathLaws.Frozen.KS.ProjectedFeller.IsProjectedMarkovProcess
public import PathLaws.Frozen.KS.ProjectedFeller.KernelProbability
public import PathLaws.Frozen.KS.ProjectedFeller.ProcessMeasurable
public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionSelf

import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionAddConstant
import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCompAe
import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
import GreensCDRP.WalshChaos.RnFieldMeasurable
import GreensCDRP.Noise.BandIndep
import GreensCDRP.Noise.SigmaBasic
import KPZHorizon.Frozen.SHE.Green.SheGreenShiftInvariant
import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
variable (D : Submodule ℝ (Fin N → ℝ)) (g : HeightTuple N → Fin N → ℝ)
variable (hD : ∀ f, g f ∈ D) (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c)
variable (P : Measure Ω) (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
variable (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z)
variable (hgc : Continuous g)

private theorem shift_apply (f : HeightTuple N) (c : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    (shift f c i).1 x = (f i).1 x + c i := rfl

private theorem project_shift (f : HeightTuple N) (c : Fin N → ℝ) (hc : c ∈ D) :
    projectState D g hD hg (shift f c) = projectState D g hD hg f := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext x
  change (shift (shift f c) (-g (shift f c)) i).1 x = (shift f (-g f) i).1 x
  rw [hg f c hc]
  simp only [shift_apply, Pi.neg_apply, Pi.add_apply]
  ring

private theorem project_fixed (f : State g) : projectState D g hD hg f.1 = f := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext x
  change (shift f.1 (-g f.1) i).1 x = (f.1 i).1 x
  rw [f.2]
  simp [shift_apply]

omit [IsProbabilityMeasure P] in
private theorem diagonal (ω : physicalSamples P Z) (s : ℝ) (f : HeightTuple N) :
    evolve ω ⟨(s, s), le_rfl⟩ f = f := by
  funext i
  exact physicalEvolution_self _ _ _ _

include W hW hZ in
private theorem map_regularSampleLaw :
    (regularSampleLaw P Z W hW hZ : Measure (physicalSamples P Z)).map Subtype.val = P := by
  change (P.comap (Subtype.val : physicalSamples P Z → Ω)).map Subtype.val = P
  -- The regular-sample inclusion pushes the comap law to a full-mass restriction.
  have hS : MeasurableSet (physicalSamples P Z) := (measurableSet_toMeasurable _ _).compl
  rw [map_comap_subtype_coe hS P]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (mem_ae_iff_prob_eq_one hS).mpr
  have hprob := (regularSampleLaw P Z W hW hZ).prop.measure_univ
  change P.comap (Subtype.val : physicalSamples P Z → Ω) univ = 1 at hprob
  rwa [comap_subtype_coe_apply hS, image_univ, Subtype.range_coe] at hprob

include W hW hZ in
private theorem cocycle_ae (μ : ProbabilityMeasure (HeightTuple N)) (s t : ℝ≥0)
    (hst : s ≤ t) :
    ∀ᵐ p ∂(μ : Measure (HeightTuple N)).prod (regularSampleLaw P Z W hW hZ : Measure (physicalSamples P Z)),
      process D g hD hg P Z t p =
        projectedEvolution D g hD hg P Z p.2 ⟨(s, t), hst⟩
          (process D g hD hg P Z s p).1 := by
  let Q := (regularSampleLaw P Z W hW hZ : Measure (physicalSamples P Z))
  -- Composition holds simultaneously for all inputs on the Green event.
  have hcomp := physicalEvolution_comp_ae P W hW Z hZ
  rw [← map_regularSampleLaw P Z W hW hZ] at hcomp
  have hsub := ae_of_ae_map measurable_subtype_coe.aemeasurable hcomp
  have hω := (measurePreserving_snd (μ := (μ : Measure (HeightTuple N))) (ν := Q)).quasiMeasurePreserving.ae hsub
  filter_upwards [hω] with p hp
  obtain ⟨hz, hcomp⟩ := hp
  let a := evolve p.2 ⟨(0, s), s.2⟩ p.1
  have hcompose : evolve p.2 ⟨(s, t), hst⟩ a = evolve p.2 ⟨(0, t), t.2⟩ p.1 := by
    funext i
    exact hcomp (p.1 i) 0 s t s.2 hst
  have hshift : evolve p.2 ⟨(s, t), hst⟩ (shift a (-g a)) =
      shift (evolve p.2 ⟨(s, t), hst⟩ a) (-g a) := by
    funext i
    exact physicalEvolution_add_constant _ _ _ _ _ _ _
  -- Factor the shift out of the second leg, then cancel it under projection.
  change projectState D g hD hg (evolve p.2 ⟨(0, t), t.2⟩ p.1) =
    projectState D g hD hg (evolve p.2 ⟨(s, t), hst⟩ (shift a (-g a)))
  rw [hshift, project_shift D g hD hg _ _ (D.neg_mem (hD a)), hcompose]

private def slabReadout (s t : ℝ) (hst : s < t) : C(ℝ × ℝ, ↥strictTimeOrderedQuadruples) :=
  ⟨fun yx => ⟨(s, yx.1, t, yx.2), hst⟩, by fun_prop⟩

private noncomputable def greenSlab (Z : NormalizedGreenField Ω) (s t : ℝ) (hst : s < t)
    (ω : Ω) : C(ℝ × ℝ, ℝ) :=
  (sheGreen (Z ω) 1).comp (slabReadout s t hst)

omit [IsProbabilityMeasure P] in
include W hZ in
private theorem measurable_greenSlab (s t : ℝ) (hst : s < t) :
    Measurable[noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.mpr hst)]
      (greenSlab Z s t hst) := by
  refine (@ContinuousMap.measurable_iff_eval (ℝ × ℝ) ℝ _ _ _ _ _ _ _ _ Ω
    (noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.mpr hst)) _).mpr ?_
  intro yx
  exact measurable_const.mul
    (measurable_noiseSigma_rnField_apply P W Z hZ s yx.1 t yx.2 1 hst)

include W hW hZ in
private theorem slab_stationary (s t : ℝ) (hst : s < t) :
    IdentDistrib (greenSlab Z 0 (t - s) (sub_pos.mpr hst)) (greenSlab Z s t hst) P P := by
  -- Restrict the time-translation identity for the full Green field to spatial endpoints.
  have hread : Measurable (fun H : C(↥strictTimeOrderedQuadruples, ℝ) =>
      H.comp (slabReadout 0 (t - s) (sub_pos.mpr hst))) :=
    (ContinuousMap.continuous_precomp _).measurable
  have hshift := (KPZHorizon.she_green_shift_invariant P W hW Z hZ 1 zero_lt_one s 0).comp hread
  refine hshift.trans (IdentDistrib.of_ae_eq hshift.aemeasurable_snd
    (Eventually.of_forall fun ω => ?_))
  ext yx
  change sheGreen (Z ω) 1 ⟨(0 + s, yx.1 + 0, t - s + s, yx.2 + 0), _⟩ =
    sheGreen (Z ω) 1 ⟨(s, yx.1, t, yx.2), hst⟩
  apply congrArg (sheGreen (Z ω) 1)
  apply Subtype.ext
  simp

private theorem measurable_height_of_eval {X : Type*} [MeasurableSpace X]
    {F : X → ↥ckpz} (hF : ∀ x, Measurable (fun p => (F p).1 x)) : Measurable F := by
  let read (f : ↥ckpz) : C(ℝ, ℝ) := ⟨f.1, f.2.1⟩
  have hc : Continuous read := by
    apply continuous_iff_le_induced.mpr
    change ckpzTopology ≤ _
    rw [GreensCDRP.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  have hi : Function.Injective read := fun _ _ h =>
    Subtype.ext (congrArg (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) h)
  exact (hc.measurableEmbedding hi).measurable_comp_iff.mp
    (ContinuousMap.measurable_iff_eval.mpr hF)

private theorem measurable_of_slab_formula {X : Type*} [MeasurableSpace X]
    {I H : X → HeightTuple N} {L : X → C(ℝ × ℝ, ℝ)}
    (hI : Measurable I) (hL : Measurable L)
    (hH : ∀ p i x,
      Integrable (fun y => L p (y, x) * Real.exp ((I p i).1 y)) ∧
      (H p i).1 x = Real.log (∫ y, L p (y, x) * Real.exp ((I p i).1 y))) :
    Measurable H := by
  apply Measurable.of_eval
  intro i
  apply measurable_height_of_eval
  intro x
  have mi : Measurable (fun p => I p i) := (measurable_pi_apply i).comp hI
  have mI : Measurable (fun p : X × ℝ => (I p.1 i).1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable (fun p => (I p i).2.1)
      (fun y => (continuous_height_eval y).measurable.comp mi)).comp measurable_swap
  have mL : Measurable (fun p : X × ℝ => L p.1 (p.2, x)) :=
    continuous_eval.measurable.comp
      ((hL.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
  have m := Real.measurable_log.comp
    ((mL.mul (Real.measurable_exp.comp mI)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  convert m using 1
  funext p
  exact (hH p i x).2

omit [IsProbabilityMeasure P] in
private theorem evolve_slab_formula (s t : ℝ) (hst : s < t)
    (ω : physicalSamples P Z) (f : HeightTuple N) (i : Fin N) (x : ℝ) :
    Integrable (fun y => greenSlab Z s t hst ω.1 (y, x) * Real.exp ((f i).1 y)) ∧
    (evolve ω ⟨(s, t), hst.le⟩ f i).1 x =
      Real.log (∫ y, greenSlab Z s t hst ω.1 (y, x) * Real.exp ((f i).1 y)) := by
  have h := (physicalEvolution_characterization_of_unique (Z ω.1)
    (sample_has_evolution_provider ω)).1.2.1 (f i) s t hst x
  exact ⟨h.1, h.2.2⟩

include hgc in
private theorem measurable_projectState :
    Measurable (projectState D g hD hg) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply measurable_height_of_eval
  intro x
  change Measurable (fun f : HeightTuple N => (shift f (-g f) i).1 x)
  simp only [shift_apply, Pi.neg_apply]
  exact ((continuous_height_eval x).measurable.comp (measurable_pi_apply i)).add
    (((measurable_pi_apply i).comp hgc.measurable).neg)

omit [IsProbabilityMeasure P] in
include W hZ hgc in
private theorem measurable_past_process (s r : ℝ≥0) (hr : r ≤ s) :
    Measurable[(inferInstance : MeasurableSpace (HeightTuple N)).prod
      ((noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s)).comap Subtype.val)]
      (process D g hD hg P Z r) := by
  let : MeasurableSpace (physicalSamples P Z) :=
    (noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s)).comap Subtype.val
  have mproj := measurable_projectState D g hD hg hgc
  rcases eq_or_lt_of_le r.2 with hr0 | hr0
  · have heq : r = 0 := NNReal.eq (by simpa using hr0.symm)
    subst r
    have he : (process D g hD hg P Z 0) =
        fun p => projectState D g hD hg p.1 := by
      funext p
      change projectState D g hD hg (evolve p.2 ⟨(0, 0), le_rfl⟩ p.1) = _
      rw [diagonal]
    rw [he]
    exact mproj.comp measurable_fst
  · let L := greenSlab Z 0 r hr0
    have hband : noiseSigma P W (0 : ℝ) (r : ℝ) (EReal.coe_lt_coe_iff.mpr hr0) ≤
        noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s) :=
      noiseSigma_mono P W _ _ bot_le (EReal.coe_le_coe_iff.mpr hr)
    have mL : Measurable (fun p : HeightTuple N × physicalSamples P Z => L p.2.1) :=
      ((measurable_greenSlab P Z W hZ 0 r hr0).mono hband le_rfl).comp
        ((comap_measurable Subtype.val).comp measurable_snd)
    exact mproj.comp (measurable_of_slab_formula measurable_fst mL
      (fun p i x => evolve_slab_formula P Z 0 r hr0 p.2 p.1 i x))

omit [IsProbabilityMeasure P] in
private theorem slab_solution (s t : ℝ) (hst : s < t) [Nonempty (HeightTuple N)] :
    ∃ F : HeightTuple N × C(ℝ × ℝ, ℝ) → HeightTuple N, Measurable F ∧
      (∀ f (ω : physicalSamples P Z),
        evolve ω ⟨(s, t), hst.le⟩ f = F (f, greenSlab Z s t hst ω.1)) ∧
      (∀ f (ω : physicalSamples P Z),
        evolve ω ⟨(0, t - s), (sub_pos.mpr hst).le⟩ f =
          F (f, greenSlab Z 0 (t - s) (sub_pos.mpr hst) ω.1)) := by
  -- Use one domain containing inputs from both intervals so the factor map is shared.
  let X := HeightTuple N × (physicalSamples P Z ⊕ physicalSamples P Z)
  let L : X → C(ℝ × ℝ, ℝ) := fun p =>
    p.2.elim (fun ω => greenSlab Z s t hst ω.1)
      (fun ω => greenSlab Z 0 (t - s) (sub_pos.mpr hst) ω.1)
  let H : X → HeightTuple N := fun p =>
    p.2.elim (fun ω => evolve ω ⟨(s, t), hst.le⟩ p.1)
      (fun ω => evolve ω ⟨(0, t - s), (sub_pos.mpr hst).le⟩ p.1)
  let read : X → HeightTuple N × C(ℝ × ℝ, ℝ) := fun p => (p.1, L p)
  let : MeasurableSpace X := MeasurableSpace.comap read inferInstance
  have mread : Measurable read := comap_measurable _
  have mH : Measurable H := by
    apply measurable_of_slab_formula (measurable_fst.comp mread) (measurable_snd.comp mread)
    rintro ⟨f, ω | ω⟩ i x
    · exact evolve_slab_formula P Z s t hst ω f i x
    · exact evolve_slab_formula P Z 0 (t - s) (sub_pos.mpr hst) ω f i x
  -- The physical formula is measurable for the tuple and the observed slab alone.
  obtain ⟨F, mF, hF⟩ := mH.exists_eq_measurable_comp
  exact ⟨F, mF, fun f ω => congrFun hF (f, Sum.inl ω),
    fun f ω => congrFun hF (f, Sum.inr ω)⟩

private theorem indep_comap_of_map {X Y : Type*} {a b : MeasurableSpace Y}
    [MeasurableSpace X] [MeasurableSpace Y] (ha : a ≤ (inferInstance : MeasurableSpace Y))
    (hb : b ≤ (inferInstance : MeasurableSpace Y))
    {f : X → Y} (hf : Measurable f) {ν : Measure X}
    (h : Indep a b (ν.map f)) : Indep (a.comap f) (b.comap f) ν := by
  apply (Indep_iff _ _ _).mpr
  intro S T hS hT
  obtain ⟨S, mS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  obtain ⟨T, mT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
  simpa only [Measure.map_apply hf (ha S mS), Measure.map_apply hf (hb T mT),
    Measure.map_apply hf ((ha S mS).inter (hb T mT)), preimage_inter] using (Indep_iff _ _ _).mp h S T mS mT

private theorem restricted_joint_law {X Y E L : Type*} {m : MeasurableSpace Y}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E] [MeasurableSpace L]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (hm : m ≤ (inferInstance : MeasurableSpace Y))
    {F : X × Y → E} (mF : Measurable[(inferInstance : MeasurableSpace X).prod m] F)
    {G : Y → L} (mG : Measurable G) (hG : Indep m (MeasurableSpace.comap G inferInstance) ν)
    {A : Set (X × Y)} (hA : MeasurableSet[(inferInstance : MeasurableSpace X).prod m] A) :
    ((μ.prod ν).restrict A).map (fun p => (F p, G p.2)) =
      (((μ.prod ν).restrict A).map F).prod (ν.map G) := by
  have hle : (inferInstance : MeasurableSpace X).prod m ≤
      (inferInstance : MeasurableSpace (X × Y)) :=
    sup_le_sup_left (MeasurableSpace.comap_mono (g := (Prod.snd : X × Y → Y)) hm) _
  have mF' : Measurable F := mF.mono hle le_rfl
  have hA' := hle A hA
  have mJ : Measurable (fun p : X × Y => (F p, G p.2)) :=
    mF'.prodMk (mG.comp measurable_snd)
  -- For a rectangle, fix the starting tuple and use independence on the noise section.
  apply Measure.ext_prod
  intro B C hB hC
  rw [Measure.map_apply mJ (hB.prod hC), Measure.prod_prod, Measure.map_apply mF' hB,
    Measure.map_apply mG hC, Measure.restrict_apply (mJ (hB.prod hC)),
    Measure.restrict_apply (mF' hB), Measure.prod_apply ((mJ (hB.prod hC)).inter hA'),
    Measure.prod_apply ((mF' hB).inter hA')]
  rw [← lintegral_mul_const _ (measurable_measure_prodMk_left ((mF' hB).inter hA'))]
  apply lintegral_congr
  intro x
  let Bx := Prod.mk x ⁻¹' (F ⁻¹' B ∩ A)
  have mBx : MeasurableSet[m] Bx := by
    let : MeasurableSpace Y := m
    exact measurable_prodMk_left ((mF hB).inter hA)
  have mC : MeasurableSet[(inferInstance : MeasurableSpace L).comap G] (G ⁻¹' C) :=
    comap_measurable G hC
  have heq : Prod.mk x ⁻¹' ((fun p => (F p, G p.2)) ⁻¹' (B ×ˢ C) ∩ A) =
      Bx ∩ G ⁻¹' C := by
    ext y
    change ((F (x, y) ∈ B ∧ G y ∈ C) ∧ (x, y) ∈ A) ↔
      ((F (x, y) ∈ B ∧ (x, y) ∈ A) ∧ G y ∈ C)
    tauto
  rw [heq]
  exact (Indep_iff _ _ _).mp hG Bx (G ⁻¹' C) mBx mC

include W hW hZ hgc in
/-- The restricted transition identity of Proposition 2.1(i), `prop:projected-feller`.
The constant-shift computation uses `physicalEvolution_add_constant`, and the
future slab uses `measurable_noiseSigma_rnField_apply`,
`indep_noiseSigma_noiseSigma_top`, and `KPZHorizon.she_green_shift_invariant`. -/
theorem projectedEvolution_restricted_transition
    (μ : ProbabilityMeasure (HeightTuple N)) (s t : ℝ≥0) (hst : s ≤ t)
    (A : Set (HeightTuple N × physicalSamples P Z))
    (hA : MeasurableSet[past D g hD hg P Z s] A) :
    let M := (μ : Measure (HeightTuple N)).prod (regularSampleLaw P Z W hW hZ : Measure (physicalSamples P Z))
    Measure.map (process D g hD hg P Z t) (M.restrict A) =
      (Measure.map (process D g hD hg P Z s) (M.restrict A)).bind
        (timeSlice (kernel D g hD hg P Z W hW hZ hgc) (t - s)) := by
  let Q := (regularSampleLaw P Z W hW hZ : Measure (physicalSamples P Z))
  let M := (μ : Measure (HeightTuple N)).prod Q
  let K := kernel D g hD hg P Z W hW hZ hgc
  change (M.restrict A).map (process D g hD hg P Z t) =
    ((M.restrict A).map (process D g hD hg P Z s)).bind (timeSlice K (t - s))
  rcases eq_or_lt_of_le hst with rfl | hlt
  · -- At equal times the transition fixes each projected state.
    rw [tsub_self]
    have hzero : (timeSlice K 0 : State g → Measure (State g)) = Measure.dirac := by
      funext f
      change Q.map (fun ω => projectState D g hD hg (evolve ω ⟨(0, 0), le_rfl⟩ f.1)) =
        Measure.dirac f
      simp_rw [diagonal P Z, project_fixed D g hD hg]
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hzero, Measure.bind_dirac]
  · let u : ℝ≥0 := t - s
    have huu : (u : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
    have hlt' : (s : ℝ) < (t : ℝ) := hlt
    let S := physicalSamples P Z
    let bands := (noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s),
      noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s))
    let L := greenSlab Z s t hlt'
    let L₀ := greenSlab Z 0 (t - s : ℝ) (sub_pos.mpr hlt')
    let G := L ∘ (Subtype.val : S → Ω)
    let G₀ := L₀ ∘ (Subtype.val : S → Ω)
    let X := process D g hD hg P Z s
    let sampleBands := (bands.1.comap (Subtype.val : S → Ω),
      bands.2.comap (Subtype.val : S → Ω))
    have hmPast : bands.1 ≤ (inferInstance : MeasurableSpace Ω) := noiseSigma_le P W hW.1 _ _ _
    have hmFuture : bands.2 ≤ (inferInstance : MeasurableSpace Ω) := noiseSigma_le P W hW.1 _ _ _
    have hm : sampleBands.1 ≤ (inferInstance : MeasurableSpace S) := MeasurableSpace.comap_mono hmPast
    have mX : Measurable[(inferInstance : MeasurableSpace (HeightTuple N)).prod sampleBands.1] X :=
      measurable_past_process D g hD hg P Z W hZ hgc s s le_rfl
    have hA' : MeasurableSet[(inferInstance : MeasurableSpace (HeightTuple N)).prod sampleBands.1] A := by
      apply (iSup_le fun r : Iic s =>
        (measurable_past_process D g hD hg P Z W hZ hgc s r.1 r.2).comap_le) A hA
    have mLFuture : Measurable[bands.2] L :=
      (measurable_greenSlab P Z W hZ s t hlt').mono
        (noiseSigma_mono P W _ _ le_rfl le_top) le_rfl
    have mG : Measurable G := (mLFuture.mono hmFuture le_rfl).comp measurable_subtype_coe
    have mL₀ : Measurable L₀ :=
      (measurable_greenSlab P Z W hZ 0 _ (sub_pos.mpr hlt')).mono
        (noiseSigma_le P W hW.1 _ _ _) le_rfl
    have mG₀ : Measurable G₀ := mL₀.comp measurable_subtype_coe
    -- Both the time-cut state and the event are measurable for the start and the past noise.
    -- Pull independence back to the regular sample law using its full-mass inclusion.
    have hQ : Q.map (Subtype.val : S → Ω) = P := map_regularSampleLaw P Z W hW hZ
    have hI := indep_noiseSigma_noiseSigma_top P W hW ⊥ (s : ℝ) (EReal.bot_lt_coe s)
    have hIQ : Indep sampleBands.1 sampleBands.2 Q := by
      apply indep_comap_of_map (a := bands.1) (b := bands.2) hmPast hmFuture
        measurable_subtype_coe
      rw [hQ]
      exact hI
    have hIG : Indep sampleBands.1 (MeasurableSpace.comap G inferInstance) Q :=
      indep_of_indep_of_le hIQ le_rfl ((mLFuture.comp (comap_measurable Subtype.val)).comap_le)
    have hjoint := restricted_joint_law (μ : Measure (HeightTuple N)) Q hm mX mG hIG hA'
    -- Time translation identifies the law of the elapsed-time slab under the same regular law.
    have hlaw : Q.map G = Q.map G₀ := by
      change Q.map (L ∘ Subtype.val) = Q.map (L₀ ∘ Subtype.val)
      rw [← Measure.map_map (mLFuture.mono hmFuture le_rfl) measurable_subtype_coe,
        ← Measure.map_map mL₀ measurable_subtype_coe, hQ]
      exact (slab_stationary P Z W hW hZ s t hlt').map_eq.symm
    let : Nonempty (HeightTuple N) := μ.nonempty
    obtain ⟨F, mF, hF, hF₀⟩ := slab_solution (N := N) P Z s t hlt'
    let out : State g × C(ℝ × ℝ, ℝ) → State g := fun p =>
      projectState D g hD hg (F (p.1.1, p.2))
    have mout : Measurable out := (measurable_projectState D g hD hg hgc).comp
      (mF.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
    have mX' : Measurable X := mX.mono
      (sup_le_sup_left (MeasurableSpace.comap_mono
        (g := (Prod.snd : HeightTuple N × S → S)) hm) _) le_rfl
    have mJ : Measurable (fun p : HeightTuple N × S => (X p, G p.2)) :=
      mX'.prodMk (mG.comp measurable_snd)
    -- Replace the evolved state by the cut state acted on by the future slab.
    have hcut : process D g hD hg P Z t =ᵐ[M.restrict A] fun p => out (X p, G p.2) := by
      apply ae_restrict_of_ae
      filter_upwards [cocycle_ae D g hD hg P Z W hW hZ μ s t hst] with p hp
      rw [hp]
      exact congrArg (projectState D g hD hg) (hF (X p).1 p.2)
    rw [Measure.map_congr hcut]
    change (M.restrict A).map (out ∘ fun p => (X p, G p.2)) = _
    rw [← Measure.map_map mout mJ, hjoint, hlaw]
    -- Integrate the solution map against the product of the restricted state law and slab law.
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply mout hB, Measure.prod_apply (mout hB),
      Measure.bind_apply hB (timeSlice K u).measurable.aemeasurable]
    apply lintegral_congr
    intro f
    have mB : MeasurableSet (Prod.mk f ⁻¹' (out ⁻¹' B)) :=
      measurable_prodMk_left (mout hB)
    rw [Measure.map_apply mG₀ mB]
    change Q (G₀ ⁻¹' (Prod.mk f ⁻¹' (out ⁻¹' B))) =
      Q.map (fun ω => projectedEvolution D g hD hg P Z ω ⟨(0, u), u.2⟩ f.1) B
    have heq (ω : S) : projectedEvolution D g hD hg P Z ω ⟨(0, u), u.2⟩ f.1 =
        out (f, G₀ ω) := by
      change projectState D g hD hg (evolve ω ⟨(0, (u : ℝ)), u.2⟩ f.1) = _
      have ht : (⟨(0, (u : ℝ)), u.2⟩ : {st : ℝ × ℝ // st.1 ≤ st.2}) =
          ⟨(0, (t : ℝ) - (s : ℝ)), (sub_pos.mpr hlt').le⟩ :=
        Subtype.ext (congrArg (fun r : ℝ => (0, r)) huu)
      rw [ht, hF₀]
      rfl
    simp_rw [heq]
    have mOut₀ : Measurable (fun ω : S => out (f, G₀ ω)) :=
      mout.comp (measurable_const.prodMk mG₀)
    exact (Measure.map_apply mOut₀ hB).symm

end PathLaws.KS.ProjectedFeller
