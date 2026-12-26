module

public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import PathLaws.Frozen.KS.ProjectedFeller.TimeSlice
import PathLaws.Provider.KS.ProjectedFeller.ProjectedKernelSemigroupAux
import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionAddConstant
import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCompAe
import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionSelf
import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamplesProbability

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
variable (D : Submodule ℝ (Fin N → ℝ)) (g : HeightTuple N → Fin N → ℝ)
variable (hD : ∀ f, g f ∈ D) (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c)
variable (P : Measure Ω) (Z : NormalizedGreenField Ω)

private theorem projectState_shift (f : HeightTuple N) (c : Fin N → ℝ) (hc : c ∈ D) :
    projectState D g hD hg (shift f c) = projectState D g hD hg f := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext x
  have he : g (shift f c) i = g f i + c i := congrFun (hg f c hc) i
  change (f i).1 x + c i + -(g (shift f c) i) = (f i).1 x + -(g f i)
  rw [he]
  abel

private theorem projectedEvolution_comp_ae [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z)
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (f : State g) :
    ∀ᵐ ω : physicalSamples P Z ∂P.comap Subtype.val,
      projectedEvolution D g hD hg P Z ω ⟨(a, c), hab.trans hbc⟩ f.1 =
        projectedEvolution D g hD hg P Z ω ⟨(b, c), hbc⟩
          (projectedEvolution D g hD hg P Z ω ⟨(a, b), hab⟩ f.1).1 := by
  have hmeas : MeasurableSet (physicalSamples P Z) := (measurableSet_toMeasurable _ _).compl
  -- Restrict the all-times physical composition event to the regular sample law.
  have hphysical := physicalEvolution_comp_ae P W hW Z hZ
  have hregular := (ae_restrict_iff_subtype hmeas).mp
    (ae_mono Measure.restrict_le_self hphysical)
  filter_upwards [hregular] with ω hω
  obtain ⟨_, hcocycle⟩ := hω
  let u := evolve ω ⟨(a, b), hab⟩ f.1
  have hcomp : evolve ω ⟨(a, c), hab.trans hbc⟩ f.1 = evolve ω ⟨(b, c), hbc⟩ u := by
    funext i
    exact (hcocycle (f.1 i) a b c hab hbc).symm
  -- Factoring the exponential of the subtracted constant through the later slab
  -- adds that constant after evolving. The terminal projection cancels it.
  have hshift : evolve ω ⟨(b, c), hbc⟩ (shift u (-g u)) =
      shift (evolve ω ⟨(b, c), hbc⟩ u) (-g u) := by
    funext i
    exact physicalEvolution_add_constant (Z ω.1) _ (u i) (-g u i) b c hbc
  change projectState D g hD hg (evolve ω ⟨(a, c), hab.trans hbc⟩ f.1) =
    projectState D g hD hg (evolve ω ⟨(b, c), hbc⟩ (shift u (-g u)))
  rw [hcomp, hshift, projectState_shift D g hD hg _ _ (D.neg_mem (hD u))]

private theorem timeSlice_zero [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z)
    (hgc : Continuous g) :
    timeSlice (kernel D g hD hg P Z W hW hZ hgc) 0 = Kernel.id := by
  apply Kernel.ext
  intro f
  -- On the time diagonal the physical flow is the identity and the state is already pinned.
  have hzero (ω : physicalSamples P Z) :
      projectedEvolution D g hD hg P Z ω ⟨(0, 0), le_rfl⟩ f.1 = f := by
    have hevolve : evolve ω ⟨(0, 0), le_rfl⟩ f.1 = f.1 := by
      funext i
      exact physicalEvolution_self (Z ω.1) _ (f.1 i) 0
    change projectState D g hD hg (evolve ω ⟨(0, 0), le_rfl⟩ f.1) = f
    rw [hevolve]
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    change (f.1 i).1 x + (-g f.1) i = (f.1 i).1 x
    rw [f.2]
    simp only [Pi.neg_apply, Pi.zero_apply, neg_zero, add_zero]
  change (P.comap (Subtype.val : physicalSamples P Z → Ω)).map
    (fun ω => projectedEvolution D g hD hg P Z ω ⟨(0, 0), le_rfl⟩ f.1) = Kernel.id f
  let := physicalSamples_probability P Z W hW hZ
  rw [show (fun ω : physicalSamples P Z =>
    projectedEvolution D g hD hg P Z ω ⟨(0, 0), le_rfl⟩ f.1) = fun _ => f from funext hzero,
    Measure.map_const, measure_univ, one_smul, Kernel.id_apply]

private theorem timeSlice_comp_of_pos [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W) (hZ : IsNormalizedGreenField P W Z)
    (hgc : Continuous g) (s t : ℝ≥0) (hs : 0 < (s : ℝ)) (ht : 0 < (t : ℝ))
    (f : State g) :
    timeSlice (kernel D g hD hg P Z W hW hZ hgc) (s + t) f =
      ((timeSlice (kernel D g hD hg P Z W hW hZ hgc) t) ∘ₖ
        (timeSlice (kernel D g hD hg P Z W hW hZ hgc) s)) f := by
  let μ := P.comap (Subtype.val : physicalSamples P Z → Ω)
  let : IsProbabilityMeasure μ := physicalSamples_probability P Z W hW hZ
  let X : physicalSamples P Z → State g :=
    fun ω => projectedEvolution D g hD hg P Z ω ⟨(0, s), hs.le⟩ f.1
  let S (r : ℝ) (ω : physicalSamples P Z) :=
    normalizedGreenTimeSlab (Z ω.1) r (r + t) (lt_add_of_pos_right r ht)
  let Y₀ : physicalSamples P Z → C(ℝ × ℝ, ℝ) :=
    fun ω => normalizedGreenTimeSlab (Z ω.1) 0 t ht
  -- Use one readout for the second leg and the slab of the same duration at the origin.
  obtain ⟨F, hF, hread⟩ := exists_projected_evolution_slab_readout D g hD hg P Z hgc f t ht
  obtain ⟨G, hG, hearly⟩ := exists_projected_evolution_slab_readout D g hD hg P Z hgc f s hs
  have hXread : X = fun ω => G (normalizedGreenTimeSlab (Z ω.1) 0 s hs, f) := by
    funext ω
    simpa only [X, zero_add] using hearly 0 ω f
  have hY₀ : Measurable Y₀ :=
    (measurable_normalizedGreenTimeSlab Z hZ.1 0 t ht).comp measurable_subtype_coe
  have hY : Measurable (S s) :=
    (measurable_normalizedGreenTimeSlab Z hZ.1 s (s + t) (lt_add_of_pos_right _ ht)).comp
      measurable_subtype_coe
  have hGf : Measurable (fun z => G (z, f)) :=
    hG.comp (measurable_id.prodMk measurable_const)
  have hX : Measurable X := by
    rw [hXread]
    exact hGf.comp ((measurable_normalizedGreenTimeSlab Z hZ.1 0 s hs).comp measurable_subtype_coe)
  have hind : IndepFun X (S s) μ := by
    rw [hXread]
    exact (indep_slabs_regularSampleLaw P W hW Z hZ 0 s (s + t) hs
      (lt_add_of_pos_right _ ht)).comp hGf measurable_id
  have hshift : μ.map (S s) = μ.map Y₀ := regularSampleLaw_slab_timeShift P W hW Z hZ s t ht
  let read : State g × C(ℝ × ℝ, ℝ) → State g := fun p => F (p.2, p.1)
  have hreadMeas : Measurable read := hF.comp (measurable_snd.prodMk measurable_fst)
  -- The almost-sure cocycle inserts the projected early state into the future readout.
  have hcocycle : (fun ω : physicalSamples P Z =>
      projectedEvolution D g hD hg P Z ω ⟨(0, ↑(s + t)), (s + t).2⟩ f.1) =ᵐ[μ]
        fun ω => read (X ω, S s ω) := by
    filter_upwards [projectedEvolution_comp_ae D g hD hg P Z W hW hZ 0 s (s + t) hs.le
      (lt_add_of_pos_right _ ht).le f] with ω hω
    exact hω.trans (hread s ω (X ω))
  -- Replace the joint law by its product, translate the future law, and integrate its sections.
  have hjoint : μ.map (fun ω => (X ω, S s ω)) = (μ.map X).prod (μ.map Y₀) :=
    (hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).trans
      (congrArg ((μ.map X).prod) hshift)
  apply Measure.ext
  intro A hA
  rw [Kernel.comp_apply' _ _ _ hA]
  have hsection (x : State g) :
      (μ.map Y₀) (Prod.mk x ⁻¹' (read ⁻¹' A)) =
        timeSlice (kernel D g hD hg P Z W hW hZ hgc) t x A := by
    rw [Measure.map_apply hY₀ (measurable_prodMk_left (hreadMeas hA))]
    have heq : (fun ω : physicalSamples P Z =>
        projectedEvolution D g hD hg P Z ω ⟨(0, t), t.2⟩ x.1) =
        (fun ω => read (x, Y₀ ω)) := by
      funext ω
      simpa only [read, Y₀, zero_add] using hread 0 ω x
    change _ = μ.map _ A
    have hm : Measurable (fun ω => read (x, Y₀ ω)) :=
      hreadMeas.comp (measurable_const.prodMk hY₀)
    rw [heq, Measure.map_apply hm hA]
    rfl
  change μ.map (fun ω : physicalSamples P Z =>
    projectedEvolution D g hD hg P Z ω ⟨(0, ↑(s + t)), (s + t).2⟩ f.1) A = _
  rw [Measure.map_congr hcocycle]
  change (μ.map (read ∘ fun ω => (X ω, S s ω))) A = _
  rw [← Measure.map_map hreadMeas (hX.prodMk hY), hjoint, Measure.map_apply hreadMeas hA,
    Measure.prod_apply (hreadMeas hA)]
  simp_rw [hsection]
  rfl

/-- The identity and composition of the projected semigroup on the state space of KS-E7
in Dunlap–Sørensen, `prop:projected-feller`. -/
theorem projectedKernel_semigroup_provider
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g) :
    let K := kernel D g hD hg P Z W hW hZ hgc
    timeSlice K 0 = Kernel.id ∧
      ∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s) := by
  dsimp only
  have hzero := timeSlice_zero D g hD hg P Z W hW hZ hgc
  refine ⟨hzero, ?_⟩
  intro s t
  -- The two endpoint cuts use the zero-time identity.
  by_cases hs : s = 0
  · simp only [hs, zero_add, hzero, Kernel.comp_id]
  by_cases ht : t = 0
  · simp only [ht, add_zero, hzero, Kernel.id_comp]
  apply Kernel.ext
  intro f
  exact timeSlice_comp_of_pos D g hD hg P Z W hW hZ hgc s t
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))
    f

end PathLaws.KS.ProjectedFeller
end
