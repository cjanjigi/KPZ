module

public import PathLaws.Measure.ComplexFredholmSeriesAux
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorGeometry
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

section
open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Topology
open KPZErgodicity.GridTail

noncomputable section

private theorem restrict_box_Ioc_eq_Icc {k : ℕ} (l u : Fin k → ℝ) :
    (volume : Measure (Fin k → ℝ)).restrict (univ.pi fun i => Ioc (l i) (u i)) =
      volume.restrict (univ.pi fun i => Icc (l i) (u i)) := by
  change (Measure.pi fun _ : Fin k => volume).restrict _ = (Measure.pi fun _ : Fin k => volume).restrict _
  simp only [Measure.restrict_pi_pi, restrict_Ioc_eq_restrict_Icc]

-- Expand the product of intervals by choosing one subinterval in each coordinate.
private theorem integral_box_partition {k : ℕ} {J : Type*} [Fintype J]
    (l u : Fin k → ℝ) (L U : Fin k → J → ℝ)
    (hd : ∀ i, Pairwise (fun j j' => Disjoint (Ioc (L i j) (U i j)) (Ioc (L i j') (U i j'))))
    (hu : ∀ i, ⋃ j, Ioc (L i j) (U i j) = Ioc (l i) (u i)) (F : (Fin k → ℝ) → ℂ)
    (hF : IntegrableOn F (univ.pi fun i => Icc (l i) (u i))) :
    (∀ b : Fin k → J, IntegrableOn F (univ.pi fun i => Icc (L i (b i)) (U i (b i)))) ∧
    (∫ x in (univ : Set (Fin k)).pi (fun i => Icc (l i) (u i)), F x) =
      ∑ b : Fin k → J, ∫ x in (univ : Set (Fin k)).pi (fun i => Icc (L i (b i)) (U i (b i))), F x := by
  classical
  let S := fun b : Fin k → J => (univ : Set (Fin k)).pi fun i => Ioc (L i (b i)) (U i (b i))
  have hS (b) : MeasurableSet (S b) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hcover : ⋃ b, S b = (univ : Set (Fin k)).pi fun i => Ioc (l i) (u i) := by
    ext x
    simp only [S, mem_iUnion, mem_univ_pi, ← hu]
    exact ⟨fun ⟨b, hb⟩ i => ⟨b i, hb i⟩, fun h =>
      ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩⟩
  have hdisj : Pairwise (fun b c => Disjoint (S b) (S c)) := by
    intro b c hbc
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ c i := Function.ne_iff.mp hbc
    exact Set.disjoint_left.mpr fun _ hb hc => Set.disjoint_left.mp (hd i hi)
      (mem_univ_pi.mp hb i) (mem_univ_pi.mp hc i)
  have hμ : (volume : Measure (Fin k → ℝ)).restrict (univ.pi fun i => Icc (l i) (u i)) =
      ∑ b, volume.restrict (S b) := by
    rw [← restrict_box_Ioc_eq_Icc, ← hcover, Measure.restrict_iUnion hdisj hS, Measure.sum_fintype]
  have hi (b) : IntegrableOn F (S b) := hF.mono_set (fun x hx => mem_univ_pi.mpr fun i =>
    Ioc_subset_Icc_self (hu i ▸ mem_iUnion.mpr ⟨b i, mem_univ_pi.mp hx i⟩))
  constructor
  · intro b
    rw [IntegrableOn, ← restrict_box_Ioc_eq_Icc]
    exact hi b
  rw [hμ, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro b _
    rw [← restrict_box_Ioc_eq_Icc]
  · exact fun b _ => hi b

private abbrev UnitSegment := Icc (0 : ℝ) 1

private def angleVolume (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => volume.restrict UnitSegment

private theorem ae_product_unitSegment (m : ℕ) :
    ∀ᵐ x : Fin m → ℝ ∂angleVolume m, ∀ i, x i ∈ UnitSegment :=
  eventually_all.mpr fun _ =>
    Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)

/-- The integrability argument of `integrable_contour_product` applies
to a joint open domain containing the product of the contour images. -/
private theorem integrable_distinct_contours {m : ℕ} (γ : Fin m → ℝ → ℂ)
    (hc : ∀ i, ContinuousOn (γ i) UnitSegment)
    (hd : ∀ i, IntegrableOn (deriv (γ i)) UnitSegment)
    (U : Set (Fin m → ℂ)) (F : (Fin m → ℂ) → ℂ) (hF : ContinuousOn F U)
    (hγ : MapsTo (fun x => fun i => γ i (x i)) (univ.pi fun _ => UnitSegment) U) :
    Integrable (fun x : Fin m → ℝ => F (fun i => γ i (x i)) * ∏ i, deriv (γ i) (x i))
      (angleVolume m) := by
  let C : Set (Fin m → ℝ) := univ.pi fun _ => UnitSegment
  have hm : ContinuousOn (fun x : Fin m → ℝ => F (fun i => γ i (x i))) C := by
    apply hF.comp
    · exact continuousOn_pi.mpr fun i => (hc i).comp (continuous_apply i).continuousOn
        (fun x hx => mem_univ_pi.mp hx i)
    · exact hγ
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).exists_bound_of_continuousOn hm
  apply (Integrable.fintype_prod hd).bdd_mul
  · change AEStronglyMeasurable _ (angleVolume m)
    rw [angleVolume, ← Measure.restrict_pi_pi]
    exact hm.aestronglyMeasurable (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  · exact (ae_product_unitSegment m).mono fun x hx => hM x (mem_univ_pi.mpr hx)

/-- The Fubini replacement in `integral_contour_product_eq` for the
distinct coordinate contours needed in BCF `vertLines`. -/
private theorem integral_distinct_contours_eq {m : ℕ} (γ : Fin m → Bool → ℝ → ℂ) (U : Fin m → Set ℂ)
    (hc : ∀ i b, ContinuousOn (γ i b) (Icc 0 1))
    (hγ : ∀ i b, MapsTo (γ i b) (Icc 0 1) (U i))
    (hd : ∀ i b, IntegrableOn (deriv (γ i b)) (Icc 0 1))
    (hline : ∀ i (f : ℂ → ℂ), DifferentiableOn ℂ f (U i) →
      (∀ g ∈ ({γ i false, γ i true} : Set (ℝ → ℂ)),
        IntegrableOn (fun x => f (g x) * deriv g x) (Icc 0 1)) ∧
      (∫ x in Icc (0 : ℝ) 1, f (γ i true x) * deriv (γ i true) x) =
        ∫ x in Icc (0 : ℝ) 1, f (γ i false x) * deriv (γ i false) x)
    (F : (Fin m → ℂ) → ℂ) (hF : AnalyticOnNhd ℂ F (univ.pi U)) :
    let μ := Measure.pi (fun _ : Fin m => volume.restrict (Icc 0 1))
    let G := fun (s : Fin m → Bool) (x : Fin m → ℝ) =>
      F (fun i => γ i (s i) (x i)) * ∏ i, deriv (γ i (s i)) (x i)
    (∀ s, Integrable (G s) μ) ∧
      (∫ x, G (fun _ => true) x ∂μ) = ∫ x, G (fun _ => false) x ∂μ := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let G := fun (s : Fin m → Bool) (x : Fin m → ℝ) =>
    F (fun i => γ i (s i) (x i)) * ∏ i, deriv (γ i (s i)) (x i)
  have hi (s : Fin m → Bool) : Integrable (G s) (Measure.pi fun _ => μ) :=
    integrable_distinct_contours (fun i => γ i (s i)) (fun i => hc i (s i))
      (fun i => hd i (s i)) (univ.pi U) F hF.continuousOn
      (fun x hx => mem_univ_pi.mpr fun i => hγ i (s i) (mem_univ_pi.mp hx i))
  refine ⟨hi, ?_⟩
  change (∫ x, G (fun _ => true) x ∂(Measure.pi fun _ => μ)) =
    ∫ x, G (fun _ => false) x ∂(Measure.pi fun _ => μ)
  have hreplace (s : Fin m → Bool) (i : Fin m) :
      (∫ x, G (Function.update s i true) x ∂(Measure.pi fun _ => μ)) =
        ∫ x, G (Function.update s i false) x ∂(Measure.pi fun _ => μ) := by
    cases m with
    | zero => exact i.elim0
    | succ n =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
      have he : MeasurePreserving e.symm
          (μ.prod (Measure.pi fun _ : Fin n => μ)) (Measure.pi fun _ : Fin (n+1) => μ) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm e
      have hfub (b : Bool) :
          (∫ x, G (Function.update s i b) x ∂(Measure.pi fun _ => μ)) =
            ∫ w : Fin n → ℝ, ∫ x, G (Function.update s i b) (i.insertNth (α := fun _ => ℝ) x w) ∂μ
              ∂(Measure.pi fun _ => μ) := by
        calc
          _ = ∫ p, (G (Function.update s i b) ∘ e.symm) p
              ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := (he.integral_comp' _).symm
          _ = _ := integral_prod_symm _ (he.integrable_comp_of_integrable (hi _))
      rw [hfub true, hfub false]
      apply integral_congr_ae
      filter_upwards [ae_product_unitSegment n] with w hw
      let z (j : Fin n) := γ (i.succAbove j) (s (i.succAbove j)) (w j)
      let f (v : ℂ) := F (i.insertNth v z)
      have hf : DifferentiableOn ℂ f (U i) := by
        intro v hv
        have hz : i.insertNth v z ∈ univ.pi U := by
          apply mem_univ_pi.mpr
          rw [i.forall_iff_succAbove]
          refine ⟨?_, fun j => ?_⟩
          · simpa only [Fin.insertNth_apply_same] using hv
          · simpa only [Fin.insertNth_apply_succAbove] using hγ _ _ (hw j)
        have ha : AnalyticAt ℂ (fun v => i.insertNth (α := fun _ => ℂ) v z) v := by
          apply AnalyticAt.pi
          rw [i.forall_iff_succAbove]
          exact ⟨analyticAt_id.congr (Eventually.of_forall fun x =>
              (Fin.insertNth_apply_same (α := fun _ => ℂ) i x z).symm),
            fun j => by simpa only [Fin.insertNth_apply_succAbove] using
              (analyticAt_const (𝕜 := ℂ) (x := v) (v := z j))⟩
        exact ((hF _ hz).comp (f := fun v => i.insertNth (α := fun _ => ℂ) v z) ha).differentiableAt.differentiableWithinAt
      have hsplit (b : Bool) (x : ℝ) :
          G (Function.update s i b) (i.insertNth (α := fun _ => ℝ) x w) =
            (∏ j : Fin n, deriv (γ (i.succAbove j) (s (i.succAbove j))) (w j)) *
              (f (γ i b x) * deriv (γ i b) x) := by
        have harg :
            (fun j => γ j (Function.update s i b j) (i.insertNth (α := fun _ => ℝ) x w j)) =
              i.insertNth (α := fun _ => ℂ) (γ i b x) z := by
          ext j
          revert j
          rw [i.forall_iff_succAbove]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.update_self,
            Function.update_of_ne (Fin.succAbove_ne _ _), z]
          exact ⟨trivial, fun _ => trivial⟩
        change F _ * (∏ j, deriv (γ j (Function.update s i b j)) (i.insertNth (α := fun _ => ℝ) x w j)) = _
        rw [harg, i.prod_univ_succAbove]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.update_self,
          Function.update_of_ne (Fin.succAbove_ne _ _), f]
        ring
      simp_rw [hsplit, integral_const_mul]
      exact congrArg (_ * ·) (hline i f hf).2
  -- Replace the finitely many coordinates by induction on the set already changed.
  have hsets (t : Finset (Fin m)) :
      (∫ x, G (fun i => decide (i ∈ t)) x ∂(Measure.pi fun _ => μ)) =
        ∫ x, G (fun _ => false) x ∂(Measure.pi fun _ => μ) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hit ih =>
      have hf : Function.update (fun j => decide (j ∈ t)) i false =
          (fun j => decide (j ∈ t)) := by
        ext j
        by_cases hj : j = i
        · simp [hj, hit]
        · simp [Function.update_of_ne hj]
      have ht : Function.update (fun j => decide (j ∈ t)) i true =
          (fun j => decide (j ∈ insert i t)) := by
        ext j
        by_cases hj : j = i
        · simp [hj]
        · simp [Finset.mem_insert, hj]
      rw [← ht, hreplace, hf, ih]
  simpa only [Finset.mem_univ, decide_true] using hsets Finset.univ

/-- The bounded deformation in BCF `vertLines` with distinct contours.
Compactness gives coordinate neighborhoods for the finite replacements. -/
private theorem vertLines_product_homotopy {m : ℕ} (γ : Fin m → ℝ → ℝ → ℂ)
    (U : Set (Fin m → ℂ)) (hU : IsOpen U)
    (hc : ∀ i, ContinuousOn (Function.uncurry (γ i)) (UnitSegment ×ˢ UnitSegment))
    (hmap : ∀ s ∈ UnitSegment, MapsTo (fun x => fun i => γ i s (x i))
      (univ.pi fun _ => UnitSegment) U)
    (hclosed : ∀ i s, s ∈ UnitSegment → γ i s 0 = γ i s 1)
    (hsmooth : ∀ i s, s ∈ UnitSegment → ∃ (n : ℕ) (u : Fin (n + 2) → ℝ),
      StrictMono u ∧ u 0 = 0 ∧ u (Fin.last (n + 1)) = 1 ∧
        ∀ j : Fin (n + 1), ContDiffOn ℝ 1 (γ i s) (Icc (u j.castSucc) (u j.succ)))
    (F : (Fin m → ℂ) → ℂ) (hF : AnalyticOnNhd ℂ F U) :
    let G := fun s (t : Fin m → ℝ) => F (fun i => γ i s (t i)) * ∏ i, deriv (γ i s) (t i)
    (∀ s ∈ UnitSegment, Integrable (G s) (angleVolume m)) ∧
      (∫ t, G 0 t ∂angleVolume m) = ∫ t, G 1 t ∂angleVolume m := by
  intro G
  have hcont (i : Fin m) (s : UnitSegment) : ContinuousOn (γ i s) UnitSegment :=
    (hc i).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨s.2, ht⟩)
  have hd (s : UnitSegment) (i : Fin m) : IntegrableOn (deriv (γ i s)) UnitSegment :=
    integrableOn_deriv_of_piecewise_contDiff _ (hsmooth i s s.2)
  have hi (s : UnitSegment) : Integrable (G s) (angleVolume m) :=
    integrable_distinct_contours (fun i => γ i s) (fun i => hcont i s) (hd s) U F
      hF.continuousOn (hmap s s.2)
  refine ⟨fun s hs => hi ⟨s, hs⟩, ?_⟩
  let M := fun s : UnitSegment => ∫ t, G s t ∂angleVolume m
  have hl : IsLocallyConstant M := (IsLocallyConstant.iff_eventually_eq M).mpr fun s => by
    let V : Set (Fin m → ℝ) := univ.pi fun _ => UnitSegment
    let z : (Fin m → ℝ) → (Fin m → ℂ) := fun t i => γ i s (t i)
    have hz : ContinuousOn z V := continuousOn_pi.mpr fun i =>
      (hcont i s).comp (continuous_apply i).continuousOn (fun t ht => mem_univ_pi.mp ht i)
    have hK := (isCompact_univ_pi fun _ => isCompact_Icc).image_of_continuousOn hz
    obtain ⟨d, hd0, hU'⟩ := hK.exists_thickening_subset_open hU (image_subset_iff.mpr (hmap s s.2))
    let ε := d / 2
    have hε : 0 < ε := half_pos hd0
    let B := fun i : Fin m => ⋃ t ∈ UnitSegment, ball (γ i s t) (2 * ε)
    have hB : univ.pi B ⊆ U := by
      intro w hw
      have hex (i : Fin m) : ∃ t ∈ UnitSegment, dist (w i) (γ i s t) < 2 * ε := by
        simpa only [B, mem_iUnion, exists_prop, mem_ball] using mem_univ_pi.mp hw i
      choose t ht hdist using hex
      apply hU' (mem_thickening_iff.mpr ⟨z t, ⟨t, mem_univ_pi.mpr ht, rfl⟩, ?_⟩)
      exact ((dist_pi_lt_iff (by positivity : 0 < 2 * ε)).mpr hdist).trans_le (by dsimp only [ε]; linarith)
    -- Shrink the neighborhood of the homotopy parameter so every mixed choice lies in the boxes.
    have hnear (i : Fin m) : ∀ᶠ s' : UnitSegment in 𝓝 s, ∀ t ∈ UnitSegment,
        dist (γ i s' t) (γ i s t) < ε := by
      have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hc i)
      obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
      filter_upwards [ball_mem_nhds s hδ] with s' hs' t ht
      apply hclose (s'.1, t) ⟨s'.2, ht⟩ (s.1, t) ⟨s.2, ht⟩
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨mem_ball.mp hs', hδ⟩
    have he : ∀ᶠ s' : UnitSegment in 𝓝 s, ∀ i, ∀ t ∈ UnitSegment, dist (γ i s' t) (γ i s t) < ε :=
      ((eventually_all_finite (Set.finite_univ : (univ : Set (Fin m)).Finite)).mpr
        (fun i _ => hnear i)).mono (fun _ h i => h i (mem_univ i))
    filter_upwards [he] with s' hs'
    let Γ := fun (i : Fin m) (b : Bool) => γ i (if b then s'.1 else s.1)
    have hΓ (i) (b : Bool) : MapsTo (Γ i b) UnitSegment (B i) := by
      intro t ht
      refine mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, ?_⟩⟩
      cases b
      · exact mem_ball_self (by positivity)
      · exact (hs' i t ht).trans (by linarith)
    have hLine (i) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (B i)) :=
      (integral_mul_deriv_eq_of_close_closed_contours (γ i s) (γ i s')
        (fun g hg => by
          rcases mem_insert_iff.mp hg with rfl | hg
          · exact hcont i s
          · rw [mem_singleton_iff.mp hg]
            exact hcont i s')
        (fun g hg => by
          rcases mem_insert_iff.mp hg with rfl | hg
          · exact hclosed i s s.2
          · rw [mem_singleton_iff.mp hg]
            exact hclosed i s' s'.2)
        (fun g hg => by
          rcases mem_insert_iff.mp hg with rfl | hg
          · exact hsmooth i s s.2
          · rw [mem_singleton_iff.mp hg]
            exact hsmooth i s' s'.2)
        ε hε (fun t ht _ hw => mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, hw⟩⟩) (hs' i) f hf)
    exact (integral_distinct_contours_eq Γ B
      (fun i b => by cases b; exact hcont i s; exact hcont i s') hΓ
      (fun i b => by cases b; exact hd s i; exact hd s' i)
      hLine F (hF.mono hB)).2
  have : PreconnectedSpace UnitSegment := Subtype.preconnectedSpace isPreconnected_Icc
  exact hl.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ (⟨0, by simp [UnitSegment]⟩ : UnitSegment))
    (mem_univ (⟨1, by simp [UnitSegment]⟩ : UnitSegment))

end
end

section
open Complex MeasureTheory Metric Set
open scoped BigOperators Topology
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private def nestedPoleFree {k : ℕ} (q : QParameter) : Set (Fin k → ℂ) :=
  {z | (∀ j, z j ≠ 0 ∧ z j ≠ 1) ∧ ∀ i j, i < j → z i ≠ (q.1 : ℂ) * z j}

private theorem isOpen_nestedPoleFree {k : ℕ} (q : QParameter) :
    IsOpen (nestedPoleFree (k := k) q) := by
  classical
  let U : Fin k → Fin k → Set (Fin k → ℂ) :=
    fun i j => if i < j then {z | z i ≠ (q.1 : ℂ) * z j} else univ
  have hU (i j : Fin k) : IsOpen (U i j) := by
    by_cases h : i < j
    · have hc : Continuous (fun z : Fin k → ℂ => (q.1 : ℂ) * z j) :=
        continuous_const.mul (continuous_apply j)
      simpa only [U, h, ite_true] using
        isOpen_ne_fun (continuous_apply i) hc
    · simp [U, h]
  have hsets : nestedPoleFree (k := k) q =
      ((⋂ j, {z : Fin k → ℂ | z j ≠ 0} ∩ {z | z j ≠ 1}) ∩ ⋂ i, ⋂ j, U i j) := by
    ext z
    simp only [nestedPoleFree, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    apply and_congr_right'
    constructor
    · intro h i j
      by_cases hij : i < j
      · simpa only [U, hij, ite_true, mem_ofPred_eq] using h i j hij
      · simp [U, hij]
    · intro h i j hij
      simpa only [U, hij, ite_true, mem_ofPred_eq] using h i j
  rw [hsets]
  exact (isOpen_iInter_of_finite fun j =>
    (isOpen_ne_fun (continuous_apply j) continuous_const).inter
      (isOpen_ne_fun (continuous_apply j) continuous_const)).inter
        (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hU i))

private def nestedCoefficient (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (z : Fin k → ℂ) : ℂ :=
  ∏ j, Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * z j) /
    (z j * (1 - z j) ^ (N + 1)) *
    ∏ i, if i < j then (q.1 : ℂ) * (z i - z j) / (z i - (q.1 : ℂ) * z j) else 1

private theorem analyticOnNhd_nestedCoefficient (N k : ℕ) (q : QParameter) (γ : PositiveTime) :
    AnalyticOnNhd ℂ (nestedCoefficient N k q γ) (nestedPoleFree q) := by
  intro z hz
  have hz₁ (j) := hz.1 j
  unfold nestedCoefficient
  apply Finset.analyticAt_fun_prod _ fun j _ => ?_
  have he (i : Fin k) : AnalyticAt ℂ (fun z => z i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).analyticAt _
  refine ((show AnalyticAt ℂ (fun w => Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * w j)) z from
    analyticAt_cexp.comp (analyticAt_const.mul (he j))).div
    ((he j).mul ((analyticAt_const.sub (he j)).pow _)) (mul_ne_zero (hz₁ j).1
      (pow_ne_zero _ (sub_ne_zero.mpr (hz₁ j).2.symm)))).mul ?_
  apply Finset.analyticAt_fun_prod _ fun i _ => ?_
  by_cases hij : i < j
  · simp only [hij, ite_true]
    exact (analyticAt_const.mul ((he i).sub (he j))).div
      ((he i).sub (analyticAt_const.mul (he j))) (sub_ne_zero.mpr (hz.2 i j hij))
  · simp only [hij, ite_false]
    exact analyticAt_const

/-- The bounded Cauchy deformation in BCF `vertLines`, using the
horizontal sections to preserve (q)-nesting at every intermediate contour. -/
private theorem vertLines_bounded (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (ha : ∀ i j, i < j → (a i).1 < q.1 * (a j).1)
    (R : ℝ) (hR : 2 / (1 - q.1) ≤ R) :
    let G := fun s (t : Fin k → ℝ) =>
      nestedCoefficient N k q γ (fun i => interpolatedContour (a i).1 R s (t i)) *
        ∏ i, deriv (interpolatedContour (a i).1 R s) (t i)
    (∀ s ∈ Icc (0 : ℝ) 1, Integrable (G s) (angleVolume k)) ∧
      (∫ t, G 0 t ∂angleVolume k) = ∫ t, G 1 t ∂angleVolume k := by
  have hR0 := (div_pos two_pos (sub_pos.mpr q.2.2)).trans_le hR
  apply vertLines_product_homotopy (fun i => interpolatedContour (a i).1 R)
    (nestedPoleFree q) (isOpen_nestedPoleFree q)
    (fun i => (interpolatedContour_continuous (a i).1 R hR0.le).continuousOn)
      _ (fun i s _ => interpolatedContour_closed (a i).1 R s)
      (fun i s _ => interpolatedContour_piecewise_smooth (a i).1 R s hR0)
      (nestedCoefficient N k q γ) (analyticOnNhd_nestedCoefficient N k q γ)
  intro s hs t _
  constructor
  · intro j
    let z := interpolatedContour (a j).1 R s (t j)
    have hz := interpolatedContour_boundary (a j).1 R s (t j) hR0.le hs
    have hlarge := (div_le_iff₀ (sub_pos.mpr q.2.2)).mp hR
    have hR2 : 2 ≤ R := hlarge.trans (mul_le_of_le_one_right hR0.le (by linarith [q.2.1]))
    change z ≠ 0 ∧ z ≠ 1
    constructor
    · intro he
      have h := hz.1.1
      change 0 ≤ z.re - (a j).1 at h
      rw [he, Complex.zero_re] at h
      linarith [(a j).2.1]
    · intro he
      have h : |z.im| = interpolatedWidth R s (z.re - (a j).1) := hz.2
      rw [he, Complex.one_im, abs_zero, Complex.one_re] at h
      exact (interpolatedWidth_pos hs ⟨sub_pos.mpr (a j).2.2, by linarith [(a j).2.1]⟩).ne' h.symm
  · intro i j hij
    exact (vertLines_interpolated_poles q (a i) (a j) R s (t i) (t j) hR hs (ha i j hij)).2.2

end
end
