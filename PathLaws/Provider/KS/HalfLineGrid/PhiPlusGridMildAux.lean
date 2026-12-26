module
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGridEqCylinder
public import PathLaws.Frozen.KS.HalfLineGrid.GPlusGridEqBridge
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.ICM
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.MildSolutions.SuperpositionICM
import GreensCDRP.Noise.FiltrationCompatible
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.WalshChaos.RnFieldFiltration
import PathLaws.Provider.KS.HalfLineGrid.GPlusGridLeHeat
import PathLaws.Frozen.KS.HalfLineGrid.MemInteriorMeshIndices
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- Free-heat domination in `eq:BBrep`, using the sealed `GPlusGrid_eq_bridge`. -/
theorem gridHeatWeight_integrableOn_and_bounds (ε : Ioi (0 : ℝ)) (t x s y : ℝ)
    (hst : s < t) :
    ∃ h : IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _),
      0 ≤ GPlusGrid ε t x s y hst h ∧
        GPlusGrid ε t x s y hst h ≤ G ⟨t - s, sub_pos.mpr hst⟩ (x - y) := by
  exact GPlusGrid_le_heat_provider ε t x s y hst
private theorem gridTimes_bounds (ε : Ioi (0 : ℝ)) (t : Ioi (0 : ℝ))
    (i : Fin ((interiorMeshIndices ε 0 t).card + 2)) :
    0 ≤ gridTimes ε 0 t i ∧ gridTimes ε 0 t i ≤ (t : ℝ) := by
  have hmono := (gridTimes_strictMono ε 0 t).monotone
  constructor
  · have h := hmono (Fin.zero_le i)
    simpa only [gridTimes, pinnedCoordinates_zero] using h
  · have h := hmono (Fin.le_last i)
    simpa only [gridTimes, pinnedCoordinates_last] using h
private theorem noiseFiltration_interval_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) :
    noiseFiltration P W s r hsr ≤ noiseFiltration P W 0 t (hs.trans (hsr.trans hrt)) := by
  intro A hA
  unfold noiseFiltration at hA ⊢
  simp only [MeasurableSpace.measurableSet_iInf] at hA ⊢
  intro a b ha hb
  exact hA a b (ha.trans_le (EReal.coe_le_coe_iff.2 hs))
    ((EReal.coe_le_coe_iff.2 hrt).trans_lt hb)
private theorem measurable_tiltedPinnedWeight {A : Type*} [MeasurableSpace A] {n : ℕ}
    (Z : A → NormalizedGreenFunction) (hZ : Measurable Z)
    (θ : ℝ) (τ : A → Fin (n + 2) → ℝ) (hτ : ∀ a, StrictMono (τ a))
    (ht : ∀ i, Measurable fun a => τ a i)
    (x : A → ℝ) (hx : Measurable x) (q : A → Fin (n + 1) → ℝ) (hq : Measurable q) :
    Measurable (fun a => tiltedPinnedWeight (Z a) θ (x a) (τ a) (hτ a) (q a)) := by
  have hp (i : Fin (n + 2)) : Measurable fun a => Fin.snoc (α := fun _ => ℝ) (q a) (x a) i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hx
    · rw [show (fun a => Fin.snoc (α := fun _ => ℝ) (q a) (x a) j.castSucc) =
          (fun a => q a j) from funext fun a => Fin.snoc_castSucc (α := fun _ => ℝ) (x a) (q a) j]
      exact (measurable_pi_apply j).comp hq
  refine (Real.measurable_exp.comp (measurable_const.mul (hp 0))).mul
    (Finset.measurable_prod _ fun i _ => ?_)
  have hpoint : Measurable (fun a => ((⟨(τ a i.castSucc, Fin.snoc (α := fun _ => ℝ) (q a) (x a) i.castSucc,
      τ a i.succ, Fin.snoc (α := fun _ => ℝ) (q a) (x a) i.succ), (hτ a Fin.castSucc_lt_succ).le⟩ :
        ↥timeOrderedQuadruples), (1 : ℝ))) :=
    ((ht i.castSucc).prodMk ((hp i.castSucc).prodMk ((ht i.succ).prodMk (hp i.succ)))).subtype_mk.prodMk
      measurable_const
  exact (measurable_heat.comp (((ht i.succ).sub (ht i.castSucc)).prodMk
    ((hp i.succ).sub (hp i.castSucc)))).mul ((measurable_continuousMap_orderedQuad_eval Z hZ).comp (measurable_id.prodMk hpoint))
private theorem measurable_tiltedPinned_integral {A : Type*} [MeasurableSpace A] {n : ℕ}
    (Z : A → NormalizedGreenFunction) (hZ : Measurable Z)
    (θ : ℝ) (τ : A → Fin (n + 2) → ℝ) (hτ : ∀ a, StrictMono (τ a))
    (ht : ∀ i, Measurable fun a => τ a i) (x : A → ℝ) (hx : Measurable x) :
    Measurable (fun a => ∫ q in positiveOrthant _,
      tiltedPinnedWeight (Z a) θ (x a) (τ a) (hτ a) q) := by
  have hf : Measurable (fun p : A × (Fin (n + 1) → ℝ) =>
      tiltedPinnedWeight (Z p.1) θ (x p.1) (τ p.1) (hτ p.1) p.2) :=
    measurable_tiltedPinnedWeight (Z ∘ Prod.fst) (hZ.comp measurable_fst) θ
      (τ ∘ Prod.fst) (fun p => hτ p.1) (fun i => (ht i).comp measurable_fst)
      (x ∘ Prod.fst) (hx.comp measurable_fst) Prod.snd measurable_snd
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (positiveOrthant (n + 1)))).measurable
private theorem measurable_gridGreen_integral {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → NormalizedGreenFunction) (hZ : Measurable Z) (ε : Ioi (0 : ℝ)) (θ : ℝ) :
    Measurable (fun p : Ω × Ioi (0 : ℝ) × ℝ =>
      ∫ q in positiveOrthant _, gridGreenWeight ε (Z p.1) θ p.2.1 p.2.2 p.2.1.2 q) := by
  classical
  -- On each measurable set of endpoints with the same mesh, the integral has fixed dimension.
  let mesh : (Ω × Ioi (0 : ℝ) × ℝ) → Finset ℤ := fun p => interiorMeshIndices ε 0 p.2.1
  have hmesh : Measurable mesh := by
    exact (measurable_of_countable (Finset.Ioo ⌊(0 : ℝ) / (ε : ℝ)⌋)).comp
      ((measurable_subtype_coe.comp measurable_snd.fst).div_const (ε : ℝ)).ceil
  let fiber (m : Finset ℤ) := {p | mesh p = m}
  let f := fun p : Ω × Ioi (0 : ℝ) × ℝ =>
    ∫ q in positiveOrthant _, gridGreenWeight ε (Z p.1) θ p.2.1 p.2.2 p.2.1.2 q
  have hf (m : Finset ℤ) : Measurable (fun p : fiber m => f p) := by
    let τ (p : fiber m) :=
      pinnedCoordinates (0 : ℝ) (p.1.2.1 : ℝ)
        (fun i => (m.orderEmbOfFin rfl i : ℤ) * (ε : ℝ))
    have hmono (t : Ioi (0 : ℝ)) (M : Finset ℤ) (he : M = interiorMeshIndices ε 0 t) :
        StrictMono (pinnedCoordinates (0 : ℝ) (t : ℝ)
          (fun i => (M.orderEmbOfFin rfl i : ℤ) * (ε : ℝ))) := by
      subst M
      exact gridTimes_strictMono ε 0 t
    have hτ (p : fiber m) : StrictMono (τ p) := hmono p.1.2.1 m p.2.symm
    have ht (i : Fin (m.card + 2)) : Measurable fun p => τ p i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hterm : Measurable (fun p : fiber m => (p.1.2.1 : ℝ)) :=
          measurable_subtype_coe.comp (measurable_snd.fst.comp measurable_subtype_coe)
        simpa only [τ, pinnedCoordinates_last] using hterm
      · refine Fin.cases ?_ (fun k => ?_) j
        · simpa only [τ, pinnedCoordinates_zero, Fin.castSucc_zero] using
            (measurable_const : Measurable (fun _ : fiber m => (0 : ℝ)))
        · simp only [τ, pinnedCoordinates_interior]
          exact measurable_const
    have hZm : Measurable (fun p : fiber m => Z p.1.1) :=
      hZ.comp (measurable_fst.comp measurable_subtype_coe)
    have hxm : Measurable (fun p : fiber m => p.1.2.2) :=
      measurable_snd.snd.comp measurable_subtype_coe
    have hm := measurable_tiltedPinned_integral (fun p : fiber m => Z p.1.1)
      hZm θ τ hτ ht (fun p => p.1.2.2) hxm
    have heq (z : NormalizedGreenFunction) (t : Ioi (0 : ℝ)) (x : ℝ)
        (M : Finset ℤ) (he : M = interiorMeshIndices ε 0 t) :
        (∫ q in positiveOrthant _, tiltedPinnedWeight z θ x
          (pinnedCoordinates 0 (t : ℝ) (fun i => (M.orderEmbOfFin rfl i : ℤ) * (ε : ℝ)))
          (hmono t M he) q) =
          ∫ q in positiveOrthant _, gridGreenWeight ε z θ t x t.2 q := by
      subst M
      rfl
    have he : (fun p : fiber m => f p) = _ := funext fun p =>
      (heq (Z p.1.1) p.1.2.1 p.1.2.2 m p.2.symm).symm
    rw [he]
    exact hm
  have hcover : ⋃ m, fiber m = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨mesh p, rfl⟩
  have hagree (i j : Finset ℤ) (p) (hi : p ∈ fiber i) (hj : p ∈ fiber j) :
      f (⟨p, hi⟩ : fiber i) = f (⟨p, hj⟩ : fiber j) := rfl
  have he : liftCover fiber (fun _ p => f p) hagree hcover = f := funext fun p =>
    liftCover_of_mem (i := mesh p) (show p ∈ fiber (mesh p) from rfl)
  change Measurable f
  rw [← he]
  exact measurable_liftCover fiber (fun m => hmesh (measurableSet_singleton m))
    (fun m p => f p) hf hagree hcover
private theorem measurable_gridGreen_integral_at {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (ε : Ioi (0 : ℝ)) (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ) :
    Measurable[noiseFiltration P W 0 t t.2.le] (fun ω : Ω =>
      ∫ q in positiveOrthant _, gridGreenWeight ε (Z ω) θ t x t.2 q) := by
  let n := (interiorMeshIndices ε 0 t).card
  let τ := gridTimes ε 0 t
  let m := noiseFiltration P W 0 t t.2.le
  have hp (i : Fin (n + 2)) :
      Measurable (fun q : Fin (n + 1) → ℝ => Fin.snoc (α := fun _ => ℝ) q x i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (measurable_const : Measurable (fun _ : Fin (n + 1) → ℝ => x))
    · simpa only [Fin.snoc_castSucc] using measurable_pi_apply j
  have hgreen : Measurable[MeasurableSpace.prod m inferInstance] (fun p :
      Ω × (Fin (n + 1) → ℝ) => gridGreenWeight ε (Z p.1) θ t x t.2 p.2) := by
    refine (Real.measurable_exp.comp (measurable_const.mul ((hp 0).comp measurable_snd))).mul
      (Finset.measurable_prod _ fun i _ => ?_)
    have hst : τ i.castSucc < τ i.succ := gridTimes_strictMono ε 0 t Fin.castSucc_lt_succ
    -- Each segment of the Green product uses noise inside the full time window.
    have hle := @noiseFiltration_interval_le Ω mΩ P W _ _ _ (gridTimes_bounds ε t i.castSucc).1 hst.le
      (gridTimes_bounds ε t i.succ).2
    have hfield := (@measurable_noiseFiltration_rnField Ω mΩ P W Z hZ (τ i.castSucc) (τ i.succ) hst).mono
      (sup_le_sup (MeasurableSpace.comap_mono hle) le_rfl) le_rfl
    let : MeasurableSpace Ω := m
    have hspace : Measurable (fun p : Ω × (Fin (n + 1) → ℝ) =>
        (Fin.snoc (α := fun _ => ℝ) p.2 x i.succ,
          Fin.snoc (α := fun _ => ℝ) p.2 x i.castSucc)) :=
      ((hp i.succ).prodMk (hp i.castSucc)).comp measurable_snd
    have harg : Measurable[MeasurableSpace.prod m inferInstance, borel (ℝ × ℝ × ℝ)]
        (fun p : Ω × (Fin (n + 1) → ℝ) =>
          ((1 : ℝ), Fin.snoc (α := fun _ => ℝ) p.2 x i.succ,
            Fin.snoc (α := fun _ => ℝ) p.2 x i.castSucc)) :=
      (measurable_const.prodMk hspace).mono le_rfl BorelSpace.measurable_eq.ge
    have hnorm := hfield.comp (measurable_fst.prodMk harg)
    have hheat : Measurable (fun p : Ω × (Fin (n + 1) → ℝ) =>
        heat (τ i.succ - τ i.castSucc)
          (Fin.snoc (α := fun _ => ℝ) p.2 x i.succ - Fin.snoc (α := fun _ => ℝ) p.2 x i.castSucc)) :=
      measurable_heat.comp (measurable_const.prodMk
        (((hp i.succ).sub (hp i.castSucc)).comp measurable_snd))
    exact hheat.mul hnorm
  let : MeasurableSpace Ω := m
  exact (hgreen.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Fin (n + 1) → ℝ)).restrict (positiveOrthant _))).measurable

/-- A jointly measurable, adapted representative of the cylinder integral in
`eq:phiepsdef` with KS-E41, for use with the sealed `phiPlusGrid_eq_cylinder`. -/
theorem exists_adapted_gridCylinderIntegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (ε : Ioi (0 : ℝ)) (θ : ℝ) :
    ∃ Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ,
      Measurable (fun p : Ω × Ioi (0 : ℝ) × ℝ => Φ p.2.1 p.2.2 p.1) ∧
      (∀ (t : Ioi (0 : ℝ)) (x : ℝ), Measurable[noiseFiltration P W 0 t t.2.le] (Φ t x)) ∧
      ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : Ω)
        (hΦ : IntegrableOn (gridGreenWeight ε (Z ω) θ t x t.2) (positiveOrthant _)),
        Φ t x ω = gridCylinderIntegral ε (Z ω) θ t x t.2 hΦ := by
  exact ⟨fun t x ω => ∫ q in positiveOrthant _, gridGreenWeight ε (Z ω) θ t x t.2 q,
    measurable_gridGreen_integral Z hZ.1 ε θ,
    measurable_gridGreen_integral_at P W Z hZ ε θ, fun _ _ _ _ => rfl⟩
private theorem firstMesh_indices_empty (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s)
    (hs : 0 ≤ s) (ht : (t : ℝ) ≤ ε) : interiorMeshIndices ε s t = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.2 fun k hk => ?_
  have hm := (mem_interiorMeshIndices k).1 hk
  have hkpos : 0 < (k : ℝ) := pos_of_mul_pos_left (hs.trans_lt hm.1) ε.2.le
  have hkpos_int : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  exact (hm.2.trans_le ht).not_ge (le_mul_of_one_le_left ε.2.le hkone)
private theorem gridCylinderIntegral_of_mesh_empty (ε : Ioi (0 : ℝ))
    (z : NormalizedGreenFunction) (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ)
    (hempty : interiorMeshIndices ε 0 t = ∅)
    (hΦ : IntegrableOn (gridGreenWeight ε z θ t x t.2) (positiveOrthant _)) :
    IntegrableOn (fun y => Real.exp (θ * y) * physicalGreen z t x 0 y t.2) (Ioi 0) ∧
      gridCylinderIntegral ε z θ t x t.2 hΦ =
        ∫ y in Ioi 0, Real.exp (θ * y) * physicalGreen z t x 0 y t.2 := by
  have hsingle (M : Finset ℤ) (hM : M = ∅)
      (hτ : StrictMono (pinnedCoordinates 0 (t : ℝ)
        (fun i => (M.orderEmbOfFin rfl i : ℤ) * (ε : ℝ))))
      (h : IntegrableOn (fun q => tiltedPinnedWeight z θ x _ hτ q) (positiveOrthant _)) :
      IntegrableOn (fun y => Real.exp (θ * y) * physicalGreen z t x 0 y t.2) (Ioi 0) ∧
        (∫ q in positiveOrthant _, tiltedPinnedWeight z θ x _ hτ q) =
          ∫ y in Ioi 0, Real.exp (θ * y) * physicalGreen z t x 0 y t.2 := by
    subst M
    -- The single initial coordinate carries ordinary Lebesgue measure.
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hpre : e ⁻¹' Ioi (0 : ℝ) = positiveOrthant 1 := by
      ext q
      simp only [positiveOrthant, mem_preimage, mem_Ioi, mem_ofPred_eq, Fin.forall_fin_one]
      rfl
    have hemp := (volume_preserving_funUnique (Fin 1) ℝ).restrict_preimage (measurableSet_Ioi (a := (0 : ℝ)))
    change MeasurePreserving e (volume.restrict (e ⁻¹' Ioi (0 : ℝ))) (volume.restrict (Ioi 0)) at hemp
    rw [hpre] at hemp
    let f : ℝ → ℝ := fun y => Real.exp (θ * y) * physicalGreen z t x 0 y t.2
    let τ : Fin 2 → ℝ := pinnedCoordinates 0 (t : ℝ)
      (fun i => (((∅ : Finset ℤ).orderEmbOfFin rfl i) : ℤ) * (ε : ℝ))
    have hτ' : StrictMono τ := hτ
    have he (q : Fin 1 → ℝ) :
        tiltedPinnedWeight z θ x _ hτ' q = f (e q) := by
      unfold tiltedPinnedWeight tiltedGreenWeight
      rw [Fin.prod_univ_one]
      rfl
    have hint : IntegrableOn (f ∘ e) (positiveOrthant 1) :=
      h.congr (ae_of_all _ he)
    exact ⟨(hemp.integrable_comp_emb e.measurableEmbedding).1 hint,
      (integral_congr_ae (ae_of_all _ he)).trans (hemp.integral_comp' f)⟩
  exact hsingle (interiorMeshIndices ε 0 t) hempty (gridTimes_strictMono ε 0 t) hΦ
private theorem GPlusGrid_of_mesh_empty (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) (x y : ℝ)
    (hempty : interiorMeshIndices ε s t = ∅)
    (h : IntegrableOn (gridHeatWeight ε s t y x) (positiveOrthant _)) :
    GPlusGrid ε t x s y t.2 h = heat ((t : ℝ) - s) (x - y) := by
  have hsingle (M : Finset ℤ) (hM : M = ∅)
      (hτ : StrictMono (pinnedCoordinates s (t : ℝ)
        (fun i => (M.orderEmbOfFin rfl i : ℤ) * (ε : ℝ)))) :
      (∫ q in positiveOrthant _, ∏ i : Fin (M.card + 1),
        let τ := pinnedCoordinates s (t : ℝ)
          (fun i => (M.orderEmbOfFin rfl i : ℤ) * (ε : ℝ))
        let v := pinnedCoordinates y x q
        G ⟨τ i.succ - τ i.castSucc, sub_pos.mpr (hτ Fin.castSucc_lt_succ)⟩
          (v i.succ - v i.castSucc)) = heat ((t : ℝ) - s) (x - y) := by
    subst M
    let τ : Fin 2 → ℝ := pinnedCoordinates s (t : ℝ)
      (fun i => (((∅ : Finset ℤ).orderEmbOfFin rfl i) : ℤ) * (ε : ℝ))
    have hτ' : StrictMono τ := hτ
    let g (q : Fin 0 → ℝ) (i : Fin 1) :=
      let v := pinnedCoordinates y x q
      G ⟨τ i.succ - τ i.castSucc, sub_pos.mpr (hτ' Fin.castSucc_lt_succ)⟩
          (v i.succ - v i.castSucc)
    change (∫ q in positiveOrthant 0, ∏ i, g q i) = _
    have hor : positiveOrthant 0 = univ := by ext q; simp [positiveOrthant]
    rw [hor, Measure.restrict_univ]
    simp only [Fin.prod_univ_one]
    change (∫ _ : Fin 0 → ℝ, heat ((t : ℝ) - s) (x - y)) = _
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
      rw [Measure.pi_univ, Fin.prod_univ_zero]
    rw [integral_const, Measure.real, hv, ENNReal.toReal_one, one_smul]
  exact hsingle (interiorMeshIndices ε s t) hempty (gridTimes_strictMono ε s t)

/-- The first interval in the proof of `eq:phiepsmild` with KS-E41.
The cylinder of `phiPlusGrid_eq_cylinder` retains the positive initial coordinate. -/
theorem gridCylinderIntegral_firstMesh (ε : Ioi (0 : ℝ))
    (z : NormalizedGreenFunction) (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ)
    (ht : (t : ℝ) ≤ ε)
    (hΦ : IntegrableOn (gridGreenWeight ε z θ t x t.2) (positiveOrthant _)) :
    IntegrableOn (fun y => Real.exp (θ * y) * physicalGreen z t x 0 y t.2) (Ioi 0) ∧
      gridCylinderIntegral ε z θ t x t.2 hΦ =
        ∫ y in Ioi 0, Real.exp (θ * y) * physicalGreen z t x 0 y t.2 :=
  gridCylinderIntegral_of_mesh_empty ε z θ t x (firstMesh_indices_empty ε 0 t le_rfl ht) hΦ

/-- The kernel of `eq:Gepsdef` is free heat on the first interval in `eq:phiepsmild` with KS-E41. -/
theorem GPlusGrid_firstMesh (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) (x y : ℝ)
    (hs : 0 ≤ s) (ht : (t : ℝ) ≤ ε)
    (h : IntegrableOn (gridHeatWeight ε s t y x) (positiveOrthant _)) :
    GPlusGrid ε t x s y t.2 h = heat ((t : ℝ) - s) (x - y) :=
  GPlusGrid_of_mesh_empty ε s t x y (firstMesh_indices_empty ε s t hs ht) h

/-- The positive restriction of the initial measure in `eq:Qdef` is admissible in KS-E41. -/
theorem positiveExponential_mem_icm (θ : ℝ) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (θ * y))) ∈ icm := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hmeas : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (θ * y))) := by fun_prop
  refine ⟨?_, fun a ha => ?_⟩
  · intro hzero
    have hall := (withDensity_eq_zero_iff hmeas.aemeasurable).mp hzero
    have hfalse : ∀ᵐ y ∂μ, False := hall.mono fun y hy =>
      (ENNReal.ofReal_pos.2 (Real.exp_pos (θ * y))).ne' hy
    have hn : μ ≠ 0 := by
      intro h0
      have hh := congrArg (fun m : Measure ℝ => m univ) h0
      simp [μ, Real.volume_Ioi] at hh
    have hnull := ae_iff.mp hfalse
    exact hn (Measure.measure_univ_eq_zero.mp (by simpa using hnull))
  · rw [lintegral_withDensity_eq_lintegral_mul _ hmeas (by fun_prop)]
    -- Complete the square to bound the tilted Gaussian by an integrable Gaussian.
    let c := θ ^ 2 / (2 * a)
    have hbound (y : ℝ) :
        ENNReal.ofReal (Real.exp (θ * y)) * ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ≤
          ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-(a / 2 * y ^ 2))) := by
      have hquad : a / 2 * y ^ 2 + c - θ * y = (a * y - θ) ^ 2 / (2 * a) := by
        dsimp [c]
        field_simp
        ring
      have hnonneg : 0 ≤ a / 2 * y ^ 2 + c - θ * y := hquad.symm ▸ by positivity
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hnonneg]))
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hint := (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).integrableOn (s := Ioi 0)
    simpa only [neg_mul] using hint.lintegral_lt_top

/-- The first slab of `eq:phiepsmild` with KS-E41, by applying
`GreensCDRP.isMildSolution_superposition_of_icm` to the restricted exponential measure. -/
theorem exists_mildSolution_positiveExponential {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    (∀ (t : Ioi (0 : ℝ)) (x : ℝ),
      IntegrableOn (fun y => Real.exp (θ * y) * heat (t : ℝ) (x - y)) (Ioi 0)) ∧
    ∃ U : ℝ → ℝ → Ω → ℝ,
      IsMildSolution P W 0 (noiseFiltration P W 0) 1
        (fun t x _ => ∫ y in Ioi 0, Real.exp (θ * y) * heat t (x - y)) U ∧
      ∀ᵐ ω ∂P, ∀ (t : Ioi (0 : ℝ)) (x : ℝ),
        IntegrableOn (fun y => Real.exp (θ * y) * physicalGreen (Z ω) t x 0 y t.2) (Ioi 0) ∧
          U t x ω = ∫ y in Ioi 0, Real.exp (θ * y) * physicalGreen (Z ω) t x 0 y t.2 := by
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
    (fun y => ENNReal.ofReal (Real.exp (θ * y)))
  have hμ : μ ∈ icm := positiveExponential_mem_icm θ
  have hG := isNoiseCompatible_noiseFiltration_of_isWhiteNoise Ω P W hW 0
  obtain ⟨hheat, hfinite, hmild⟩ :=
    isMildSolution_superposition_of_icm Ω P W hW Z hZ 0 1 _ hG μ hμ
  let U : ℝ → ℝ → Ω → ℝ := fun t x ω =>
    if ht : 0 < t then (superposition (Z ω) 1 0 t x ht μ).toReal else 0
  have hU t ht x ω : U t x ω = (superposition (Z ω) 1 0 t x ht μ).toReal := dite_eq_left ht
  have hmeas : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (θ * y))) := by fun_prop
  have htop : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioi 0),
      ENNReal.ofReal (Real.exp (θ * y)) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hJ (t x : ℝ) :
      (∫ y, heat (t - 0) (x - y) ∂μ) = ∫ y in Ioi 0, Real.exp (θ * y) * heat t (x - y) := by
    rw [integral_withDensity_eq_integral_toReal_smul hmeas htop]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, sub_zero]
  refine ⟨?_, U, ?_, ?_⟩
  · intro t x
    have hi := hheat t t.2 x
    rw [integrable_withDensity_iff_integrable_smul' hmeas htop] at hi
    change Integrable (fun y => Real.exp (θ * y) * heat (t : ℝ) (x - y))
      (volume.restrict (Ioi 0))
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, sub_zero] using hi
  · have hm := (hmild U hU).1
    simpa only [hJ] using hm
  · filter_upwards [hfinite, isRnField_ae_positive Ω P W hW Z hZ] with ω hfin hpos
    intro t x
    have hmeasGreen : Measurable (fun y : ℝ => physicalGreen (Z ω) t x 0 y t.2) := by
      have hz : Continuous (fun y : ℝ => (Z ω) (⟨((0 : ℝ), y, t, x), t.2.le⟩, 1)) :=
        (Z ω).continuous.comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
          continuous_const)
      exact (measurable_heat.comp (measurable_const.prodMk
        (measurable_const.sub measurable_id))).mul hz.measurable
    have hn (y : ℝ) : 0 ≤ physicalGreen (Z ω) t x 0 y t.2 :=
      mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos 0 y t x 1 t.2.le).le
    -- Positivity and finiteness of the superposition give a Bochner integral.
    have hg : Integrable (fun y => physicalGreen (Z ω) t x 0 y t.2) μ :=
      (lintegral_ofReal_ne_top_iff_integrable hmeasGreen.aestronglyMeasurable
        (ae_of_all _ hn)).1 (hfin t t.2 x).ne
    refine ⟨?_, ?_⟩
    · rw [integrable_withDensity_iff_integrable_smul' hmeas htop] at hg
      change Integrable (fun y => Real.exp (θ * y) * physicalGreen (Z ω) t x 0 y t.2)
        (volume.restrict (Ioi 0))
      simpa only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hg
    · rw [hU t t.2 x ω]
      change (∫⁻ y, ENNReal.ofReal (physicalGreen (Z ω) t x 0 y t.2) ∂μ).toReal = _
      rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all μ hn)
        hmeasGreen.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hmeas htop]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
private theorem lastMesh_indices (ε : Ioi (0 : ℝ)) (t : Ioi (0 : ℝ)) (k : ℤ)
    (hc : 0 < (k : ℝ) * ε) (hct : (k : ℝ) * ε < t)
    (ht : (t : ℝ) ≤ ((k + 1 : ℤ) : ℝ) * ε) :
    let c : Ioi (0 : ℝ) := ⟨(k : ℝ) * ε, hc⟩
    interiorMeshIndices ε 0 t = insert k (interiorMeshIndices ε 0 c) := by
  intro c
  ext j
  rw [mem_interiorMeshIndices, Finset.mem_insert, mem_interiorMeshIndices, mem_Ioo, mem_Ioo]
  constructor
  · intro hj
    have hjk : j < k + 1 := Int.cast_lt.1
      ((mul_lt_mul_iff_of_pos_right ε.2).1 (hj.2.trans_le ht))
    by_cases h : j = k
    · exact Or.inl h
    · exact Or.inr ⟨hj.1, mul_lt_mul_of_pos_right (Int.cast_lt.2 (by omega : j < k)) ε.2⟩
  · rintro (rfl | ⟨hs, he⟩)
    · exact ⟨hc, hct⟩
    · exact ⟨hs, he.trans hct⟩
private theorem strictMono_snoc_of_lt {n : ℕ} (f : Fin n → ℝ) (a : ℝ)
    (hf : StrictMono f) (ha : ∀ i, f i < a) : StrictMono (Fin.snoc f a) := by
  intro i j hij
  obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hij.trans_le (Fin.le_last j)))
  revert hij
  refine Fin.lastCases ?_ (fun j' hij => ?_) j
  · intro _
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using ha i'
  · simpa only [Fin.snoc_castSucc] using hf (Fin.castSucc_lt_castSucc_iff.1 hij)
private theorem pinnedGrid_snoc_weight {n : ℕ} (z : NormalizedGreenFunction) (θ x y t : ℝ)
    (τ : Fin (n + 2) → ℝ) (hτ : StrictMono τ) (ht : τ (Fin.last (n + 1)) < t)
    (hτ' : StrictMono (Fin.snoc τ t)) (u : Fin (n + 1) → ℝ) :
    tiltedPinnedWeight z θ x (Fin.snoc τ t) hτ' (Fin.snoc u y) =
      tiltedPinnedWeight z θ y τ hτ u *
        physicalGreen z t x (τ (Fin.last (n + 1))) y ht := by
  unfold tiltedPinnedWeight tiltedGreenWeight
  rw [Fin.prod_univ_castSucc, ← mul_assoc]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [← Fin.castSucc_succ, Fin.snoc_castSucc]
  · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
private theorem positiveOrthant_as_pi (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (positiveOrthant n) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi 0)) := by
  have hs : positiveOrthant n = univ.pi (fun _ : Fin n => Ioi (0 : ℝ)) := by
    ext q
    simp [positiveOrthant]
  rw [hs, volume_pi, Measure.restrict_pi_pi]
private theorem integral_pinnedGrid_last {n : ℕ} (z : NormalizedGreenFunction) (θ x t : ℝ)
    (τ : Fin (n + 2) → ℝ) (hτ : StrictMono τ) (ht : τ (Fin.last (n + 1)) < t)
    (hτ' : StrictMono (Fin.snoc τ t))
    (h : IntegrableOn (tiltedPinnedWeight z θ x (Fin.snoc τ t) hτ') (positiveOrthant _)) :
    let v := fun y => ∫ q in positiveOrthant _, tiltedPinnedWeight z θ y τ hτ q
    let f := fun y => physicalGreen z t x (τ (Fin.last (n + 1))) y ht * v y
    IntegrableOn f (Ioi 0) ∧
      (∫ y in Ioi 0, f y) =
        ∫ q in positiveOrthant _, tiltedPinnedWeight z θ x (Fin.snoc τ t) hτ' q := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure (Fin (n + 1) → ℝ)).restrict (positiveOrthant _)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
  have he : MeasurePreserving e (volume.restrict (positiveOrthant (n + 2))) (μ.prod ν) := by
    rw [positiveOrthant_as_pi, show ν = _ from positiveOrthant_as_pi _]
    exact measurePreserving_piFinSuccAbove (fun _ => μ) _
  have heq (p : ℝ × (Fin (n + 1) → ℝ)) : e.symm p = Fin.snoc p.2 p.1 := by
    apply e.injective
    ext <;> simp [e]
  have hprod p : tiltedPinnedWeight z θ x (Fin.snoc τ t) hτ' (e.symm p) =
      physicalGreen z t x (τ (Fin.last (n + 1))) p.1 ht *
        tiltedPinnedWeight z θ p.1 τ hτ p.2 := by
    rw [heq, pinnedGrid_snoc_weight z θ x p.1 t τ hτ ht hτ', mul_comm]
  let H (p : ℝ × (Fin (n + 1) → ℝ)) :=
    physicalGreen z t x (τ (Fin.last (n + 1))) p.1 ht * tiltedPinnedWeight z θ p.1 τ hτ p.2
  have hH : Integrable H (μ.prod ν) :=
    ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 h).congr (ae_of_all _ hprod)
  have hs (y : ℝ) : (∫ q, H (y, q) ∂ν) =
      physicalGreen z t x (τ (Fin.last (n + 1))) y ht *
        ∫ q, tiltedPinnedWeight z θ y τ hτ q ∂ν := by
    change (∫ q, physicalGreen z t x (τ (Fin.last (n + 1))) y ht *
      tiltedPinnedWeight z θ y τ hτ q ∂ν) = _
    rw [integral_const_mul]
  refine ⟨hH.integral_prod_left.congr (ae_of_all _ hs), ?_⟩
  calc
    _ = ∫ p, H p ∂(μ.prod ν) := by
      rw [integral_prod H hH]
      exact integral_congr_ae (ae_of_all _ fun y => (hs y).symm)
    _ = _ := (integral_congr_ae (ae_of_all _ fun p => (hprod p).symm)).trans
      ((he.symm e).integral_comp' (tiltedPinnedWeight z θ x (Fin.snoc τ t) hτ'))
private theorem pinnedGrid_integral_cast {a b : ℕ} (h : a = b)
    (z : NormalizedGreenFunction) (θ x : ℝ) (τ : Fin (b + 2) → ℝ) (hτ : StrictMono τ)
    (σ : Fin (a + 2) → ℝ) (hσ : StrictMono σ)
    (he : τ ∘ Fin.cast (congrArg (· + 2) h) = σ)
    (hi : IntegrableOn (tiltedPinnedWeight z θ x τ hτ) (positiveOrthant _)) :
    IntegrableOn (tiltedPinnedWeight z θ x σ hσ) (positiveOrthant _) ∧
      (∫ q in positiveOrthant _, tiltedPinnedWeight z θ x τ hτ q) =
        ∫ q in positiveOrthant _, tiltedPinnedWeight z θ x σ hσ q := by
  subst b
  have heq : τ = σ := funext fun i => congrFun he i
  subst σ
  exact ⟨hi, rfl⟩

/-- Split the cylinder in `eq:phiepsdef` at the last strict interior cut for KS-E41.
On the final interval only the single Green factor remains after the cut. -/
theorem gridCylinderIntegral_lastMesh (ε : Ioi (0 : ℝ)) (z : NormalizedGreenFunction)
    (θ x : ℝ) (t : Ioi (0 : ℝ)) (k : ℤ)
    (hc : 0 < (k : ℝ) * ε) (hct : (k : ℝ) * ε < t)
    (ht : (t : ℝ) ≤ ((k + 1 : ℤ) : ℝ) * ε)
    (hfull : IntegrableOn (gridGreenWeight ε z θ t x t.2) (positiveOrthant _))
    (hleft : ∀ y, IntegrableOn (gridGreenWeight ε z θ ((k : ℝ) * ε) y hc) (positiveOrthant _)) :
    let f := fun y => physicalGreen z t x ((k : ℝ) * ε) y hct *
      gridCylinderIntegral ε z θ ((k : ℝ) * ε) y hc (hleft y)
    IntegrableOn f (Ioi 0) ∧
      gridCylinderIntegral ε z θ t x t.2 hfull = ∫ y in Ioi 0, f y := by
  let c : Ioi (0 : ℝ) := ⟨(k : ℝ) * ε, hc⟩
  let L := interiorMeshIndices ε 0 c
  let M := interiorMeshIndices ε 0 t
  have hM : M = insert k L := lastMesh_indices ε t k hc hct ht
  have hlt (j : ℤ) (hj : j ∈ L) : j < k :=
    Int.cast_lt.1 ((mul_lt_mul_iff_of_pos_right ε.2).1 ((mem_interiorMeshIndices j).1 hj).2)
  have hcard : L.card + 1 = M.card := by
    rw [hM, Finset.card_insert_of_notMem (fun hj => (hlt k hj).false)]
  have hord : (M.orderEmbOfFin hcard.symm : Fin (L.card + 1) → ℤ) =
      Fin.snoc (L.orderEmbOfFin rfl) k := by
    symm
    refine Finset.orderEmbOfFin_unique hcard.symm ?_ ?_
    · intro i
      rw [hM]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact Finset.mem_insert_self _ _
      · rw [Fin.snoc_castSucc]
        exact Finset.mem_insert_of_mem (L.orderEmbOfFin_mem rfl j)
    · intro i j hij
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hij.trans_le (Fin.le_last j)))
      revert hij
      refine Fin.lastCases ?_ (fun j' hij => ?_) j
      · intro _
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hlt _ (L.orderEmbOfFin_mem rfl i')
      · simpa only [Fin.snoc_castSucc] using
          (L.orderEmbOfFin rfl).strictMono (Fin.castSucc_lt_castSucc_iff.1 hij)
  have hpad {a b : ℕ} (e : a = b) (f : Fin b → ℝ) :
      pinnedCoordinates 0 (t : ℝ) f ∘ Fin.cast (congrArg (· + 2) e) =
        pinnedCoordinates 0 (t : ℝ) (f ∘ Fin.cast e) := by
    subst b
    rfl
  have htimes : gridTimes ε 0 t ∘ Fin.cast (congrArg (· + 2) hcard) =
      Fin.snoc (gridTimes ε 0 c) (t : ℝ) := by
    unfold gridTimes
    rw [hpad]
    have hu : (fun i => ((M.orderEmbOfFin rfl (Fin.cast hcard i) : ℤ) : ℝ) * (ε : ℝ)) =
        Fin.snoc (fun i => ((L.orderEmbOfFin rfl i : ℤ) : ℝ) * (ε : ℝ)) (c : ℝ) := by
      have hcomp := congrArg (fun f : Fin (L.card + 1) → ℤ => (fun j : ℤ => (j : ℝ) * ε) ∘ f) hord
      rw [Fin.comp_snoc] at hcomp
      exact hcomp
    change pinnedCoordinates 0 (t : ℝ) (fun i =>
      ((M.orderEmbOfFin rfl (Fin.cast hcard i) : ℤ) : ℝ) * (ε : ℝ)) = _
    rw [hu]
    unfold pinnedCoordinates
    rw [Fin.cons_snoc_eq_snoc_cons]
  let τ := gridTimes ε 0 c
  have hl : τ (Fin.last (L.card + 1)) = (c : ℝ) := pinnedCoordinates_last _ _ _
  have hτ := gridTimes_strictMono ε 0 c
  have hterminal : τ (Fin.last (L.card + 1)) < (t : ℝ) := by rw [hl]; exact hct
  have hτ' : StrictMono (Fin.snoc τ (t : ℝ)) :=
    strictMono_snoc_of_lt τ t hτ (fun i => (hτ.monotone (Fin.le_last i)).trans_lt hterminal)
  obtain ⟨hint, he⟩ := pinnedGrid_integral_cast hcard z θ x (gridTimes ε 0 t)
    (gridTimes_strictMono ε 0 t) _ hτ' htimes hfull
  obtain ⟨hi, hs⟩ := integral_pinnedGrid_last z θ x t τ hτ hterminal hτ' hint
  have hf (y : ℝ) : physicalGreen z t x (τ (Fin.last (L.card + 1))) y hterminal *
      (∫ q in positiveOrthant _, tiltedPinnedWeight z θ y τ hτ q) =
      physicalGreen z t x ((k : ℝ) * ε) y hct *
        gridCylinderIntegral ε z θ ((k : ℝ) * ε) y hc (hleft y) := by
    have hg (s : ℝ) (hs : s < t) (e : s = (k : ℝ) * ε) :
        physicalGreen z t x s y hs = physicalGreen z t x ((k : ℝ) * ε) y hct := by subst s; rfl
    exact congrArg (· * _) (hg _ _ hl)
  exact ⟨hi.congr (ae_of_all _ hf), he.trans (hs.symm.trans (integral_congr_ae (ae_of_all _ hf)))⟩
/-- The free-heat kernel on a single mesh interval in the induction for `eq:phiepsmild`. -/
theorem GPlusGrid_meshInterval (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) (x y : ℝ) (k : ℤ)
    (hs : (k : ℝ) * ε ≤ s) (ht : (t : ℝ) ≤ ((k + 1 : ℤ) : ℝ) * ε)
    (h : IntegrableOn (gridHeatWeight ε s t y x) (positiveOrthant _)) :
    GPlusGrid ε t x s y t.2 h = heat ((t : ℝ) - s) (x - y) := by
  apply GPlusGrid_of_mesh_empty ε s t x y _ h
  refine Finset.eq_empty_iff_forall_notMem.2 fun j hj => ?_
  have hj' := (mem_interiorMeshIndices j).1 hj
  have hlo := Int.cast_lt.1 ((mul_lt_mul_iff_of_pos_right ε.2).1 (hs.trans_lt hj'.1))
  have hhi := Int.cast_lt.1 ((mul_lt_mul_iff_of_pos_right ε.2).1 (hj'.2.trans_le ht))
  omega

end PathLaws.KS

end
