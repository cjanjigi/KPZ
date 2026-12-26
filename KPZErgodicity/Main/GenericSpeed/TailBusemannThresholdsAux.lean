module

public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericTailIntegrand
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPathTail
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioMartingale
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem map_withDensity_eval {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (μ : Measure A) {e : A → D} (he : Measurable e)
    {f : D → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ e)).map e = (μ.map e).withDensity f := by
  ext S hS
  rw [Measure.map_apply he hS, withDensity_apply _ (he hS), withDensity_apply _ hS,
    setLIntegral_map hS hf he]
  rfl

private theorem strictMono_snoc_time {n : ℕ} {A : Type*} [LinearOrder A]
    {u : Fin n → A} {b : A} (hu : StrictMono u) (hb : ∀ i, u i < b) :
    StrictMono (Fin.snoc u b : Fin (n + 1) → A) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hb k
  | cast k =>
    obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hij.trans_le (Fin.le_last _)))
    simpa only [Fin.snoc_castSucc] using hu (Fin.castSucc_lt_castSucc_iff.mp hij)

private def pastEval {s t : ℝ} (hst : s ≤ t) (X : BackwardPolymerPath t)
    (a : Set.Iic s) : ℝ :=
  X ⟨a.1, a.2.trans hst⟩

private theorem pastEval_measurable {s t : ℝ} (hst : s ≤ t) : Measurable (pastEval hst) :=
  .of_eval fun _ => ContinuousMap.measurable_eval _

private noncomputable def pastMesh {s r : ℝ} (hsr : s < r) (F : Finset (Set.Iic s)) :
    Fin (F.card + 1) → Set.Iic r :=
  Fin.snoc (fun i => ⟨((F.orderIsoOfFin rfl) i).1.1,
    ((F.orderIsoOfFin rfl) i).1.2.trans hsr.le⟩) ⟨r, le_rfl⟩

private theorem pastMesh_strictMono {s r : ℝ} (hsr : s < r) (F : Finset (Set.Iic s)) :
    StrictMono (pastMesh hsr F) :=
  strictMono_snoc_time (fun _ _ hij => (F.orderIsoOfFin rfl).strictMono hij)
    fun i => ((F.orderIsoOfFin rfl) i).1.2.trans_lt hsr

private theorem meshDensity_measurable (γ : AppendixCExtension.Gamma)
    (t y : ℝ) {n : ℕ} (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Measurable (genericPolymerMeshDensity γ t y n τ hτ) := by
  unfold genericPolymerMeshDensity genericPolymerDensity genericRecoveryIntegrand
    genericGreen genericCocycle
  fun_prop

private theorem meshDensity_append
    {γ : AppendixCExtension.Gamma} {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (F : Finset (Set.Iic s)) (y z : ℝ) (u : Fin F.card → ℝ) :
    let σ := pastMesh hsr F
    let τ : Fin (F.card + 2) → Set.Iic t :=
      Fin.snoc (fun i => ⟨(σ i).1, (σ i).2.trans hrt.le⟩) ⟨t, le_rfl⟩
    let hτ : StrictMono τ :=
      strictMono_snoc_time (fun _ _ hij => pastMesh_strictMono hsr F hij)
        fun i => (σ i).2.trans_lt hrt
    genericPolymerMeshDensity γ t y (F.card + 1) τ hτ (Fin.snoc u z) =
      genericPolymerMeshDensity γ r z F.card σ (pastMesh_strictMono hsr F) u *
        genericPolymerDensity γ r t hrt z y := by
  dsimp only
  unfold genericPolymerMeshDensity
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
  · simp only [pastMesh, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

-- Conditioning on the cut amounts to splitting the last edge off each finite mesh.
private theorem generic_weighted_pastLaw
    {γ : AppendixCExtension.Gamma} {Q : GenericPolymerFamily}
    (hQ : is_generic_polymer_family γ Q)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    [IsFiniteMeasure ((Q t 0).toMeasure.withDensity
      (fun X => w (X ⟨r, hrt.le⟩)))] :
    let κ := fun z => (Q r z).toMeasure.map (pastEval hsr.le)
    Measurable κ ∧
      ((Q t 0).toMeasure.withDensity (fun X => w (X ⟨r, hrt.le⟩))).map
          (pastEval (hsr.trans hrt).le) =
        (volume.withDensity (fun z =>
          ENNReal.ofReal (genericPolymerDensity γ r t hrt z 0) * w z)).bind κ := by
  classical
  let κ := fun z => (Q r z).toMeasure.map (pastEval hsr.le)
  let μ := (Q t 0).toMeasure.withDensity (fun X => w (X ⟨r, hrt.le⟩))
  let e := pastEval (hsr.trans hrt).le
  let d := fun z => ENNReal.ofReal (genericPolymerDensity γ r t hrt z 0) * w z
  let ρ := volume.withDensity d
  let eval (F : Finset (Set.Iic s)) (u : Set.Iic s → ℝ) (i : Fin F.card) :=
    u ((F.orderIsoOfFin rfl) i).1
  have heval (F : Finset (Set.Iic s)) : Measurable (eval F) :=
    .of_eval fun _ => measurable_pi_apply _
  let D (F : Finset (Set.Iic s)) (z : ℝ) (u : Fin F.card → ℝ) :=
    ENNReal.ofReal (genericPolymerMeshDensity γ r z F.card (pastMesh hsr F)
      (pastMesh_strictMono hsr F) u)
  have hD (F : Finset (Set.Iic s)) : Measurable (Function.uncurry (D F)) := by
    unfold Function.uncurry D genericPolymerMeshDensity genericPolymerDensity
      genericRecoveryIntegrand genericGreen genericCocycle
    fun_prop
  have hshort (F : Finset (Set.Iic s)) (z : ℝ) :
      (κ z).map (eval F) = volume.withDensity (D F z) := by
    rw [Measure.map_map (heval F) (pastEval_measurable hsr.le)]
    have heq : eval F ∘ pastEval hsr.le =
        fun (X : BackwardPolymerPath r) i => X (pastMesh hsr F i.castSucc) := by
      funext X i
      simp only [Function.comp_apply, eval, pastEval, pastMesh, Fin.snoc_castSucc]
    rw [heq]
    exact (hQ r z).2 _ _ (pastMesh_strictMono hsr F) (by simp only [pastMesh, Fin.snoc_last])
  have hreorder (F : Finset (Set.Iic s)) : Measurable
      (fun (u : Fin F.card → ℝ) (i : F) => u ((F.orderIsoOfFin rfl).symm i)) :=
    .of_eval fun _ => measurable_pi_apply _
  have hcylinder (F : Finset (Set.Iic s)) (A : Set (F → ℝ)) :
      cylinder F A = eval F ⁻¹' ((fun u i => u ((F.orderIsoOfFin rfl).symm i)) ⁻¹' A) := by
    ext u
    simp only [cylinder, Set.mem_preimage, eval, OrderIso.apply_symm_apply]
    rfl
  have hκ : Measurable κ := by
    let (z : ℝ) : IsProbabilityMeasure (κ z) :=
      (Measure.isProbabilityMeasure_map_iff (pastEval_measurable hsr.le).aemeasurable).mpr
        inferInstance
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_measurableCylinders (α := fun _ : Set.Iic s => ℝ)).symm
      isPiSystem_measurableCylinders
    intro A hA
    obtain ⟨F, B, hB, rfl⟩ := (mem_measurableCylinders A).mp hA
    rw [hcylinder]
    have hB' := hreorder F hB
    simp_rw [← Measure.map_apply (heval F) hB', hshort, withDensity_apply _ hB',
      ← lintegral_indicator hB']
    exact ((hD F).indicator (measurable_snd hB')).lintegral_prod_right'
  refine ⟨hκ, ?_⟩
  have hd : Measurable d := by
    unfold d genericPolymerDensity genericRecoveryIntegrand genericGreen genericCocycle
    fun_prop
  have hmesh (F : Finset (Set.Iic s)) :
      (μ.map e).map (eval F) = (ρ.bind κ).map (eval F) := by
    let n := F.card
    let σ := pastMesh hsr F
    let τ : Fin (n + 2) → Set.Iic t :=
      Fin.snoc (fun i => ⟨(σ i).1, (σ i).2.trans hrt.le⟩) ⟨t, le_rfl⟩
    have hτ : StrictMono τ :=
      strictMono_snoc_time (fun _ _ hij => pastMesh_strictMono hsr F hij)
        fun i => (σ i).2.trans_lt hrt
    let fullEval (X : BackwardPolymerPath t) (i : Fin (n + 1)) := X (τ i.castSucc)
    let init (u : Fin (n + 1) → ℝ) (i : Fin n) := u i.castSucc
    let fullDensity (u : Fin (n + 1) → ℝ) :=
      ENNReal.ofReal (genericPolymerMeshDensity γ t 0 (n + 1) τ hτ u)
    let weight (u : Fin (n + 1) → ℝ) := w (u (Fin.last n))
    have hfullEval : Measurable fullEval := .of_eval fun _ => ContinuousMap.measurable_eval _
    have hinit : Measurable init := .of_eval fun _ => measurable_pi_apply _
    have hfullDensity : Measurable fullDensity := (meshDensity_measurable γ t 0 τ hτ).ennreal_ofReal
    have hweight : Measurable weight := hw.comp (measurable_pi_apply _)
    have hcoord (i : Fin (n + 1)) : τ i.castSucc = ⟨(σ i).1, (σ i).2.trans hrt.le⟩ :=
      Fin.snoc_castSucc _ _ _
    have hcut : (fun X : BackwardPolymerPath t => w (X ⟨r, hrt.le⟩)) = weight ∘ fullEval := by
      funext X
      dsimp only [Function.comp_apply, weight, fullEval]
      rw [hcoord (Fin.last n)]
      simp only [σ, n, pastMesh, Fin.snoc_last]
    have hproject : eval F ∘ e = init ∘ fullEval := by
      funext X i
      simp only [Function.comp_apply, eval, e, pastEval, init, fullEval, hcoord, σ, pastMesh,
        Fin.snoc_castSucc]
    have hlong : μ.map fullEval = volume.withDensity (fullDensity * weight) := by
      dsimp only [μ]
      rw [hcut, map_withDensity_eval _ hfullEval hweight,
        (hQ t 0).2 _ _ hτ (by simp only [τ, Fin.snoc_last]),
        ← withDensity_mul _ hfullDensity hweight]
    apply Measure.ext
    intro B hB
    rw [Measure.map_map (heval F) (pastEval_measurable (hsr.trans hrt).le), hproject,
      ← Measure.map_map hinit hfullEval, hlong, Measure.map_apply hinit hB,
      withDensity_apply _ (hinit hB), ← lintegral_indicator (hinit hB),
      Measure.map_apply (heval F) hB, Measure.bind_apply (heval F hB) hκ.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul volume hd (g := fun z => κ z (eval F ⁻¹' B))
        ((Measure.measurable_coe (heval F hB)).comp hκ)]
    let split := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
    have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
    have hsplit_apply (p : ℝ × (Fin n → ℝ)) : split p = Fin.snoc p.2 p.1 := by
      simp only [split, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_last']
    have hprod := ((hfullDensity.mul hweight).indicator (hinit hB)).comp split.measurable
    rw [hsplit.lintegral_map_equiv ((init ⁻¹' B).indicator (fullDensity * weight)),
      Measure.volume_eq_prod]
    change (∫⁻ p, (((init ⁻¹' B).indicator (fullDensity * weight)) ∘ split) p
      ∂volume.prod volume) = _
    rw [lintegral_prod _ hprod.aemeasurable]
    apply lintegral_congr
    intro z
    have hfactor (u : Fin n → ℝ) : (init ⁻¹' B).indicator (fullDensity * weight) (split (z, u)) =
        d z * B.indicator (D F z) u := by
      rw [hsplit_apply]
      have hinit_apply : init (Fin.snoc u z) = u := funext fun _ => Fin.snoc_castSucc _ _ _
      have hmem : Fin.snoc u z ∈ init ⁻¹' B ↔ u ∈ B := by
        rw [Set.mem_preimage, hinit_apply]
      by_cases hu : u ∈ B
      · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
        simp only [Pi.mul_apply, fullDensity, weight, Fin.snoc_last, d, D]
        have hnonneg : 0 ≤ genericPolymerMeshDensity γ r z F.card (pastMesh hsr F)
            (pastMesh_strictMono hsr F) u :=
          Finset.prod_nonneg fun _ _ => mul_nonneg (hpos _ _ _ _ _).le (Real.exp_pos _).le
        rw [meshDensity_append hsr hrt F, ENNReal.ofReal_mul hnonneg]
        ac_rfl
      · rw [Set.indicator_of_notMem (fun h => hu (hmem.mp h)), Set.indicator_of_notMem hu,
          mul_zero]
    simp_rw [Function.comp_apply, hfactor]
    rw [lintegral_const_mul _ ((hD F).of_uncurry_left.indicator hB), lintegral_indicator hB,
      ← withDensity_apply _ hB, ← hshort, Measure.map_apply (heval F) hB]
    rfl
  -- Finite cylinders generate all the earlier evaluations, including the tail event.
  let : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map _ _
  apply ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
  · intro A hA
    obtain ⟨F, B, hB, rfl⟩ := (mem_measurableCylinders A).mp hA
    rw [hcylinder]
    have hB' := hreorder F hB
    rw [← Measure.map_apply (heval F) hB', ← Measure.map_apply (heval F) hB', hmesh]
  · simpa only [Measure.map_apply (heval ∅) MeasurableSet.univ, Set.preimage_univ] using
      congrArg (fun m : Measure (Fin (∅ : Finset (Set.Iic s)).card → ℝ) => m Set.univ) (hmesh ∅)

/-- In `b<bla`, condition the weighted tail integral at the cut using the finite
mesh densities in `is_generic_polymer`. Cancel the Green quotient and add the
cocycle increments to obtain the restart integral for the displaced root. -/
theorem generic_tail_ratio_setIntegral
    {γ : AppendixCExtension.Gamma} {Q : GenericPolymerFamily}
    (hQ : is_generic_polymer_family γ Q)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (hadd : ∀ r x s y t z : ℝ,
      genericCocycle γ r x s y + genericCocycle γ s y t z = genericCocycle γ r x t z)
    {t x : ℝ} (r : GenericRatioTime γ t t 0)
    (hi : Integrable (genericRatioMartingale γ t x t 0 r) (Q t 0).toMeasure)
    {G : Set C(ℝ, ℝ)} (hG : @MeasurableSet _ genericPathTail G) :
    IntegrableOn (genericRatioMartingale γ t x t 0 r) (genericWholePath t ⁻¹' G)
        (Q t 0).toMeasure ∧
      Integrable (genericTailIntegrand γ Q G r.1 t r.2.2.1 x) volume ∧
      (∫ X in genericWholePath t ⁻¹' G, genericRatioMartingale γ t x t 0 r X
        ∂(Q t 0).toMeasure) =
      Real.exp (genericCocycle γ t 0 t x) *
        ∫ z, genericTailIntegrand γ Q G r.1 t r.2.2.1 x z := by
  let s : ℝ := min r.1 0 - 1
  have hsr : s < r.1 := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hs0 : s < 0 := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  let hrt := r.2.2.1
  let w := genericPointRatio γ t x t 0 r
  have hw : Measurable w := by
    unfold w genericPointRatio genericGreen
    fun_prop
  have hw0 (z : ℝ) : 0 ≤ w z := div_nonneg (hpos _ _ _ _ _).le (hpos _ _ _ _ _).le
  let μ := (Q t 0).toMeasure.withDensity (fun X => ENNReal.ofReal (w (X ⟨r.1, hrt.le⟩)))
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.2
  obtain ⟨hκ, hcond⟩ := generic_weighted_pastLaw hQ hpos hsr hrt hw.ennreal_ofReal
  have hGs : @MeasurableSet _ (genericPathPast s) G :=
    (iInf_le (fun a : {r : ℝ // r < 0} => genericPathPast a.1) ⟨s, hs0⟩) G hG
  obtain ⟨A, hA, hGA⟩ := MeasurableSpace.measurableSet_comap.mp hGs
  have hpre {v : ℝ} (hsv : s ≤ v) : genericWholePath v ⁻¹' G = pastEval hsv ⁻¹' A := by
    rw [← hGA, ← Set.preimage_comp]
    congr 1
    funext X a
    exact congrArg X (Subtype.ext (min_eq_left (a.2.trans hsv)))
  have hGm : MeasurableSet G := by
    rw [← hGA]
    exact (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _) hA
  have hwhole (v : ℝ) : Measurable (genericWholePath v) :=
    ContinuousMap.measurable_iff_eval.mpr fun a =>
      ContinuousMap.measurable_eval (⟨min a v, min_le_right a v⟩ : Set.Iic v)
  let p (z : ℝ) := (genericWholeLaw r.1 (Q r.1 z)).toMeasure.real G
  let d (z : ℝ) := genericPolymerDensity γ r.1 t hrt z 0
  have hd : Measurable d := by
    unfold d genericPolymerDensity genericRecoveryIntegrand genericGreen genericCocycle
    fun_prop
  have hd0 (z : ℝ) : 0 ≤ d z := mul_nonneg (hpos _ _ _ _ _).le (Real.exp_pos _).le
  have hp (z : ℝ) :
      ((Q r.1 z).toMeasure.map (pastEval hsr.le)) A = (genericWholeLaw r.1 (Q r.1 z)).toMeasure G := by
    rw [Measure.map_apply (pastEval_measurable hsr.le) hA,
      genericWholeLaw, ProbabilityMeasure.toMeasure_map, Measure.map_apply (hwhole _) hGm,
      hpre hsr.le]
  -- First insert the restart probability and the zero-root density at the cut.
  have hweighted : μ (genericWholePath t ⁻¹' G) =
      ∫⁻ z, ENNReal.ofReal (d z * w z * p z) := by
    rw [hpre (hsr.trans hrt).le, ← Measure.map_apply (pastEval_measurable _) hA, hcond,
      Measure.bind_apply hA hκ.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul volume (hd.ennreal_ofReal.fun_mul hw.ennreal_ofReal)
        (g := fun z => ((Q r.1 z).toMeasure.map (pastEval hsr.le)) A)
        ((Measure.measurable_coe hA).comp hκ)]
    apply lintegral_congr
    intro z
    simp only [Pi.mul_apply, hp]
    rw [ENNReal.ofReal_mul (mul_nonneg (hd0 z) (hw0 z)), ENNReal.ofReal_mul (hd0 z)]
    congr 1
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hpmeas : Measurable p := by
    simp only [p, measureReal_def, ← hp]
    exact ((Measure.measurable_coe hA).comp hκ).ennreal_toReal
  have hwp0 (z : ℝ) : 0 ≤ d z * w z * p z :=
    mul_nonneg (mul_nonneg (hd0 z) (hw0 z)) measureReal_nonneg
  have hwi : Integrable (fun z => d z * w z * p z) volume := by
    have hfin : (∫⁻ z, ENNReal.ofReal (d z * w z * p z)) ≠ ∞ := hweighted ▸ measure_ne_top μ _
    have htoReal (z : ℝ) : (ENNReal.ofReal (d z * w z * p z)).toReal = d z * w z * p z :=
      ENNReal.toReal_ofReal (hwp0 z)
    simpa only [htoReal] using integrable_toReal_of_lintegral_ne_top
      ((hd.fun_mul hw).fun_mul hpmeas).ennreal_ofReal.aemeasurable hfin
  have hreal : (∫ X in genericWholePath t ⁻¹' G, genericRatioMartingale γ t x t 0 r X
        ∂(Q t 0).toMeasure) = ∫ z, d z * w z * p z := by
    have hf0 : 0 ≤ genericRatioMartingale γ t x t 0 r := fun X => hw0 (X ⟨r.1, hrt.le⟩)
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf0) (integral_nonneg hwp0)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall fun X =>
      hw0 (X ⟨r.1, hrt.le⟩)), ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall hwp0),
      ← withDensity_apply _ (hwhole t hGm)]
    exact hweighted
  -- Cancel the Green quotient, then use cocycle additivity in the exponential.
  have hcancel (z : ℝ) : d z * w z * p z =
      Real.exp (genericCocycle γ t 0 t x) * genericTailIntegrand γ Q G r.1 t hrt x z := by
    simp only [d, w, p, genericTailIntegrand, genericPolymerDensity, genericRecoveryIntegrand,
      genericPointRatio, ← hadd t 0 t x r.1 z, Real.exp_add]
    field_simp [(hpos r.1 t hrt z 0).ne']
  simp_rw [hcancel] at hwi hreal
  exact ⟨hi.integrableOn, (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos _).ne') _).mp hwi,
    hreal.trans (integral_const_mul _ _)⟩

end KPZErgodicity
end
