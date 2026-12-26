module

public import PathLaws.Polymer.OCY.TodaSpectralEntranceDefs
public import PathLaws.Polymer.OCY.TodaSpectralEntranceAux
public import PathLaws.Polymer.OCY.QWhittakerLimitBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY PathLaws.Polymer.OCY.RowLiftAux

noncomputable section

private theorem measurable_compact_history (N : ℕ) (t r : ℝ≥0)
    (l : List (ℝ≥0 × (TodaState N → ℝ≥0∞))) (hl : ∀ p ∈ l, Measurable p.2) :
    Measurable (fun p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) =>
      rowLinkPastProduct (fun a i => p ⟨min a t, min_le_right _ _⟩ i) r l) := by
  induction l generalizing r with
  | nil => exact measurable_const
  | cons q l ih =>
    exact ((hl q List.mem_cons_self).comp ((WithLp.measurable_ofLp 2 _).comp
      (ContinuousMap.measurable_eval _))).mul (ih _ (fun p hp => hl p (List.mem_cons_of_mem _ hp)))

/-- The compact-path version of the history test in O'Connell `mf1`.
The endpoint kernel is determined by testing against finite upper histories
and measurable terminal events, using `toda_compact_measure_eq_of_histories`. -/
theorem toda_compact_compProd_of_histories (N : ℕ) (t : ℝ≥0) {V : Type*}
    [MeasurableSpace V]
    (μ : Measure (C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × V)) [IsFiniteMeasure μ]
    (κ : Kernel (TodaState N) V) [IsMarkovKernel κ] :
    let e := fun (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))) i => p ⟨t, le_rfl⟩ i
    let he : Measurable e := (WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval _)
    let Q := (μ.map Prod.fst).compProd (κ.comap e he)
    (∀ (l : List (ℝ≥0 × (TodaState N → ℝ≥0∞))), (∀ p ∈ l, Measurable p.2) →
      (l.map Prod.fst).sum = t → ∀ s : Set V, MeasurableSet s →
      let A := fun (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))) =>
        rowLinkPastProduct (fun r i => p ⟨min r t, min_le_right _ _⟩ i) 0 l
      (∫⁻ p, A p.1 * s.indicator (fun _ => 1) p.2 ∂μ) =
        ∫⁻ p, A p * κ (e p) s ∂μ.map Prod.fst) → μ = Q := by
  intro e he Q h
  let : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure (_ ⊗ₘ (κ.comap e he)))
  apply Measure.ext_prod
  intro A B hA hB
  let S : Set (C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × V) := univ ×ˢ B
  have hS : MeasurableSet S := MeasurableSet.univ.prod hB
  have hmap : (μ.restrict S).map Prod.fst = (Q.restrict S).map Prod.fst := by
    apply toda_compact_measure_eq_of_histories N t
    intro l hl ht
    let H := fun (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))) =>
      rowLinkPastProduct (fun r i => p ⟨min r t, min_le_right _ _⟩ i) 0 l
    have hm : Measurable H := measurable_compact_history N t 0 l hl
    have htest (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × V) :
        S.indicator (fun a => H a.1) p = H p.1 * B.indicator (fun _ => 1) p.2 := by
      by_cases hp : p.2 ∈ B <;> simp [S, hp]
    change (∫⁻ p, H p ∂(μ.restrict S).map Prod.fst) =
      ∫⁻ p, H p ∂(Q.restrict S).map Prod.fst
    rw [lintegral_map hm measurable_fst, lintegral_map hm measurable_fst,
      ← lintegral_indicator hS, ← lintegral_indicator hS]
    simp_rw [htest]
    rw [h l hl ht B hB]
    symm
    change (∫⁻ p, H p.1 * B.indicator (fun _ => 1) p.2 ∂
      (μ.map Prod.fst).compProd (κ.comap e he)) = _
    rw [Measure.lintegral_compProd (f := fun p => H p.1 * B.indicator (fun _ => 1) p.2)
      ((hm.comp measurable_fst).mul ((measurable_const.indicator hB).comp measurable_snd))]
    apply lintegral_congr
    intro p
    change (∫⁻ b, H p * B.indicator (fun _ => 1) b ∂(κ.comap e he) p) = H p * κ (e p) B
    rw [lintegral_const_mul _ (measurable_const.indicator hB), lintegral_indicator_fun_one hB,
      Kernel.comap_apply]
  have hpre : Prod.fst ⁻¹' A ∩ S = A ×ˢ B := by ext p; simp [S]
  have heq := congrArg (fun ρ : Measure C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) => ρ A) hmap
  simpa only [Measure.map_apply measurable_fst hA, Measure.restrict_apply
    (measurable_fst hA), hpre] using heq

private def finiteStartRowLift (N : ℕ) (t : ℝ≥0) (x : TodaState (N + 1))
    (b : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × C(ℝ≥0, ℝ)) :
    C(Iic t, EuclideanSpace ℝ (Fin (N + 2))) :=
  let q := Classical.choose (exists_toda_row_lift_path N) t x b.1 (scalarArc 0 t b.2)
  ⟨fun u => WithLp.toLp 2 (q u), (PiLp.continuous_toLp 2 _).comp q.continuous⟩

private theorem measurable_finiteStartRowLift (N : ℕ) (t : ℝ≥0) :
    Measurable (fun b : TodaState (N + 1) ×
      (C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × C(ℝ≥0, ℝ)) =>
      finiteStartRowLift N t b.1 b.2) :=
  ContinuousMap.measurable_iff_eval.mpr fun u => (WithLp.measurable_toLp 2 _).comp
    ((ContinuousMap.measurable_eval u).comp
      (((Classical.choose_spec (exists_toda_row_lift_path N)).1 t).measurable.comp
        (measurable_fst.prodMk (measurable_snd.fst.prodMk
          ((measurable_scalarArc 0 t).comp measurable_snd.snd)))))

private theorem finiteStartRowLift_eq (N : ℕ) (t : ℝ≥0) (x : TodaState (N + 1))
    (a : TriangleCoordinates (N + 1) × InputPaths (N + 1)) :
    finiteStartRowLift N t x (finiteStartRowDrivers N t a) =
      finiteStartTrianglePath (N + 1) t x a.1 a.2 := ContinuousMap.ext fun u => by
  rw [finiteStartTrianglePath_succ]
  exact congrArg (WithLp.toLp 2) (chosen_toda_row_lift_eq N t x _ _ u)

/-- The adjacent endpoint row in O'Connell `mf2` has the Whittaker link
conditional on the full upper compact path. The driver transport uses
`finiteStartRowDrivers_lintegral` and the history identity uses
`exists_toda_finite_start_joint_terminal_history`. -/
theorem finiteStartUpperPath_lowerEndpoint_compProd (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (hW : IsBrownianReal (fun t w => w t) W.toMeasure) :
    ∃ κ : Kernel (TodaState (N + 1)) (TodaState N), IsMarkovKernel κ ∧
      (∀ x, κ x = (entranceLaw (N + 1) x 1).map
        (fun z => ((triangleCoordinatesEquiv N).symm z).2)) ∧
      ∀ (t : ℝ≥0) (x : TodaState (N + 1)),
        let Q := ((entranceLaw (N + 1) x 1).prod (brownianInputLaw (N + 1) W)).map
          (fun a => (finiteStartTrianglePath (N + 1) t x a.1 a.2,
            fun i => (finiteStartRowDrivers N t a).1 ⟨t, le_rfl⟩ i))
        let e := fun (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 2)))) i => p ⟨t, le_rfl⟩ i
        Q = (Q.map Prod.fst).compProd (κ.comap e ((WithLp.measurable_ofLp 2 _).comp
          (ContinuousMap.measurable_eval _))) := by
  obtain ⟨Λ, hΛm, hΛ, hh⟩ := exists_toda_finite_start_joint_terminal_history N W hW
  let : IsMarkovKernel Λ := hΛm
  let κ := Λ.map Prod.snd
  let : IsMarkovKernel κ := Kernel.IsMarkovKernel.map Λ measurable_snd
  have hκ (x : TodaState (N + 1)) : κ x = (entranceLaw (N + 1) x 1).map
      (fun z => ((triangleCoordinatesEquiv N).symm z).2) := by
    have hm : Measurable (fun y : TodaState N => (x, y)) := measurable_const.prodMk measurable_id
    rw [Kernel.map_apply Λ measurable_snd, hΛ x, Measure.map_map measurable_snd hm]
    exact Measure.map_id
  refine ⟨κ, inferInstance, hκ, ?_⟩
  intro t x Q e
  let U := TodaState (N + 1)
  let V := TodaState N
  let B := C(ℝ≥0, ℝ)
  let R := C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))
  let C := C(Iic t, EuclideanSpace ℝ (Fin (N + 2)))
  let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh N)
  let M := fun y : V => (finiteStartLowerDriverLaw N W t y ψ).prod W.toMeasure
  let lift := fun (z : U) (b : R × B) =>
    (finiteStartRowLift N t z b, fun i => b.1 ⟨t, le_rfl⟩ i)
  have hlift : Measurable (fun p : U × (R × B) => lift p.1 p.2) :=
    (measurable_finiteStartRowLift N t).prodMk
      ((WithLp.measurable_ofLp 2 _).comp ((ContinuousMap.measurable_eval _).comp measurable_snd.fst))
  have hQ : Q = ((entranceLaw (N + 1) x 1).prod (brownianInputLaw (N + 1) W)).map
      (fun a => lift x (finiteStartRowDrivers N t a)) :=
    Measure.map_congr (ae_of_all _ fun a => Prod.ext (finiteStartRowLift_eq N t x a).symm rfl)
  let : IsProbabilityMeasure (entranceLaw (N + 1) x 1) := entranceLaw_probability _ _ _ zero_lt_one
  let : IsFiniteMeasure Q := by rw [hQ]; infer_instance
  -- Transport a test of the compact path and lower endpoint to the mixed lift.
  have htest (g : C × V → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ p, g p ∂Q) =
        ∫⁻ y, ∫⁻ b, g (lift x (finiteStartLowerPath N t y b.1, b.2)) ∂M y ∂κ x := by
    have hm : Measurable (fun b : R × B => lift x b) :=
      hlift.comp (measurable_const.prodMk measurable_id)
    rw [hQ, hκ x]
    refine (lintegral_map hg (hm.comp (measurable_finiteStartRowDrivers N t))).trans ?_
    exact finiteStartRowDrivers_lintegral N W hW t x ψ
      (Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh N)).2.1
      (g ∘ fun b => lift x b) (hg.comp hm)
  -- The history calculation conditions the terminal test at the same time.
  apply toda_compact_compProd_of_histories (N + 1) t Q κ
  intro l hl ht s hs
  let A := fun p : C => rowLinkPastProduct
    (fun r i => p ⟨min r t, min_le_right _ _⟩ i) 0 l
  have hA : Measurable A := measurable_compact_history (N + 1) t 0 l hl
  let G := fun p : C => A p * κ (e p) s
  have hG : Measurable G := hA.mul ((κ.measurable_coe hs).comp
    ((WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval _)))
  let J := fun p : C × V => A p.1 * s.indicator (fun _ => 1) p.2
  have hJ : Measurable J := (hA.comp measurable_fst).mul
    ((measurable_const.indicator hs).comp measurable_snd)
  change (∫⁻ p, J p ∂Q) = ∫⁻ p, G p ∂Q.map Prod.fst
  rw [htest J hJ, lintegral_map hG measurable_fst]
  refine Eq.trans ?_ (htest (G ∘ Prod.fst) (hG.comp measurable_fst)).symm
  let g : U × V → ℝ≥0∞ := fun p => s.indicator (fun _ => 1) p.2
  have hg : Measurable g := (measurable_const.indicator hs).comp measurable_snd
  have havg (u : U) : (∫⁻ y, g y ∂Λ u) = κ u s := by
    rw [← lintegral_indicator_fun_one hs, Kernel.lintegral_map _ measurable_snd _
      (measurable_const.indicator hs)]
  have hbind (H : U × V → ℝ≥0∞) : (∫⁻ z, H z ∂Λ x) = ∫⁻ y, H (x, y) ∂κ x := by
    rw [hΛ x, ← hκ x]
    exact (measurableEmbedding_prodMk_left x).lintegral_map H
  subst t
  have h := hh x l hl g hg
  simp only [hbind, havg, g] at h
  dsimp only [J, G, Function.comp_apply, lift, finiteStartRowLift, M, A, e, ψ, finiteStartLowerPath,
    finiteStartLowerDriverLaw, ContinuousMap.coe_mk, WithLp.ofLp_toLp]
  exact h

/-- O'Connell `mf2` and `gsp`: the full upper path conditions the terminal free
triangle by the Whittaker entrance law at the upper endpoint. The rank induction
uses `finiteStartUpperPath_lowerEndpoint_compProd` and `entrance_triangle_disintegration`. -/
theorem finiteStartTrianglePath_triangle_compProd (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (hW : IsBrownianReal (fun t w => w t) W.toMeasure)
    (t : ℝ≥0) :
    ∃ κ : Kernel (TodaState N) (TriangleCoordinates N), IsMarkovKernel κ ∧
      (∀ x, κ x = entranceLaw N x 1) ∧
      ∀ x : TodaState N,
        let Q := ((entranceLaw N x 1).prod (brownianInputLaw N W)).map
          (fun a => (finiteStartTrianglePath N t x a.1 a.2,
            finiteStartTriangleEndpoint N t x a.1 a.2))
        Q = (Q.map Prod.fst).compProd (κ.comap (fun p i => p ⟨t, le_rfl⟩ i)
          ((WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval _))) := by
  induction N with
  | zero =>
    obtain ⟨κ, hκm, hκ⟩ := exists_entranceLaw_kernel 0
    let : IsMarkovKernel κ := hκm
    refine ⟨κ, hκm, hκ, ?_⟩
    intro x Q
    let : IsProbabilityMeasure (entranceLaw 0 x 1) := entranceLaw_probability _ _ _ zero_lt_one
    let : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure (.map _ _))
    -- The free triangle of a single row has just one point.
    apply Measure.ext_prod
    intro A B hA hB
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    rw [Subsingleton.eq_univ_of_nonempty hne, Measure.compProd_apply_prod hA MeasurableSet.univ]
    simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ,
      Set.prod_univ, Measure.map_apply measurable_fst hA]
  | succ N ih =>
    obtain ⟨κ, hκm, hκ, hlower⟩ := ih
    obtain ⟨Λ, hΛm, hΛ, hpath⟩ := finiteStartUpperPath_lowerEndpoint_compProd N W hW
    obtain ⟨K, hKm, hK⟩ := exists_entranceLaw_kernel (N + 1)
    let : IsMarkovKernel κ := hκm
    let : IsMarkovKernel Λ := hΛm
    let : IsMarkovKernel K := hKm
    refine ⟨K, hKm, hK, ?_⟩
    intro x Q
    let R := C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))
    let U := C(Iic t, EuclideanSpace ℝ (Fin (N + 2)))
    let J := TriangleCoordinates (N + 1) × InputPaths (N + 1)
    let B := C(ℝ≥0, ℝ)
    let e := fun (p : U) i => p ⟨t, le_rfl⟩ i
    let l := fun (b : R × B) i => b.1 ⟨t, le_rfl⟩ i
    have hl : Measurable l :=
      (WithLp.measurable_ofLp 2 _).comp ((ContinuousMap.measurable_eval _).comp measurable_fst)
    let p := finiteStartRowLift N t x
    have hp : Measurable p := (measurable_finiteStartRowLift N t).comp
      (measurable_const.prodMk measurable_id)
    let d := finiteStartRowDrivers N t
    let ν := (entranceLaw (N + 1) x 1).prod (brownianInputLaw (N + 1) W)
    let A := fun a : J => (finiteStartTrianglePath (N + 1) t x a.1 a.2, l (d a))
    have htop := (measurable_finiteStartTrianglePath (N + 1) t).comp
      ((measurable_const (a := x)).prodMk (measurable_id : Measurable (id : J → J)))
    have hA : Measurable A := htop.prodMk (hl.comp (measurable_finiteStartRowDrivers N t))
    have hactual (a : J) : p (d a) = (A a).1 := finiteStartRowLift_eq N t x a
    simp only [d, finiteStartRowDrivers] at hactual
    let : IsProbabilityMeasure (entranceLaw (N + 1) x 1) := entranceLaw_probability _ _ _ zero_lt_one
    -- Split the terminal fiber into the adjacent row and its lower free triangle.
    obtain ⟨ψ, hψ, _⟩ := exists_smooth_whittaker_values N
    have hsplit (y : TodaState (N + 1)) :
        (K y).map (fun z => ((triangleCoordinatesEquiv N).symm z).swap) = (Λ y).compProd κ := by
      obtain ⟨κ', _, hfun, hprod, hmarg⟩ := entrance_triangle_disintegration N y ψ hψ _
        (Classical.choose_spec (existsUnique_whittaker_value (N + 1) y).exists)
      have hκ' : κ' = κ := Kernel.ext fun u => (hfun u).trans (hκ u).symm
      rw [hK y, hΛ y, hmarg, hprod, hκ']
    apply Measure.ext_of_lintegral
    intro f hf
    let G := fun b : (R × B) × TriangleCoordinates N => f (p b.1, triangleCoordinatesEquiv N (b.2, l b.1))
    have hG : Measurable G := hf.comp ((hp.comp measurable_fst).prodMk
      ((triangleCoordinatesEquiv N).measurable.comp (measurable_snd.prodMk (hl.comp measurable_fst))))
    let g := fun b : U × TodaState N => ∫⁻ z, f (b.1, triangleCoordinatesEquiv N (z, b.2)) ∂κ b.2
    have hg₀ : Measurable (fun b : (U × TodaState N) × TriangleCoordinates N =>
        f (b.1.1, triangleCoordinatesEquiv N (b.2, b.1.2))) :=
      hf.comp (measurable_fst.fst.prodMk ((triangleCoordinatesEquiv N).measurable.comp
        (measurable_snd.prodMk measurable_fst.snd)))
    have hg : Measurable g := hg₀.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
    let D := fun a : J => (finiteStartTrianglePath (N + 1) t x a.1 a.2,
      finiteStartTriangleEndpoint (N + 1) t x a.1 a.2)
    have hD : Measurable D := htop.prodMk ((measurable_finiteStartTriangleEndpoint (N + 1) t).comp
      ((measurable_const (a := x)).prodMk measurable_id))
    have hQ : Q.map Prod.fst = (ν.map A).map Prod.fst :=
      (Measure.map_map measurable_fst hD).trans (Measure.map_map measurable_fst hA).symm
    -- First condition the lower free triangle, then condition the adjacent row.
    rw [hQ, show Q = ν.map D from rfl, lintegral_map hf hD, Measure.lintegral_compProd hf]
    calc
      _ = ∫⁻ a, g (A a) ∂ν := by
        simpa only [G, g, A, D, l, d, finiteStartTriangleEndpoint, hactual, hκ, finiteStartRowDrivers] using
          finiteStartRowDrivers_triangle_lintegral N t W x κ hκ hlower G hG
      _ = ∫⁻ a, g a ∂ν.map A := (lintegral_map hg hA).symm
      _ = ∫⁻ q, ∫⁻ y, g (q, y) ∂Λ (e q) ∂(ν.map A).map Prod.fst :=
        (congrArg (fun μ => ∫⁻ a, g a ∂μ) (hpath t x)).trans (Measure.lintegral_compProd hg)
      _ = _ := lintegral_congr fun q => by
        change (∫⁻ y, g (q, y) ∂Λ (e q)) = ∫⁻ z, f (q, z) ∂K (e q)
        let s := (MeasurableEquiv.prodComm.trans (triangleCoordinatesEquiv N))
        have hs : Measurable (fun a => f (q, s a)) := hf.comp (measurable_const.prodMk s.measurable)
        exact (Measure.lintegral_compProd hs).symm.trans (by
          rw [← show (K (e q)).map s.symm = (Λ (e q)).compProd κ from hsplit (e q),
            lintegral_map hs s.symm.measurable]
          exact lintegral_congr fun z => congrArg (fun u => f (q, u)) (s.apply_symm_apply z))

/-- The initial trace increment in the proof of O'Connell `gmy`(3)
vanishes along centered triangles tending to the entrance minimum, using
`entrance_triangle_trace_difference_sequence_tendsto`. -/
theorem tendsto_whittakerRowIncrement_entrance (N : ℕ)
    (u : TriangleCoordinates N) (hu : ∀ z, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 z)
    (z : ℕ → TriangleCoordinates N) (M : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 u))
    (k : Fin (N + 1)) :
    Tendsto (fun n => whittakerRowIncrement N (entranceRow N (M n))
      (z n - M n • entranceRho N) k) atTop (𝓝 0) := by
  have h := entrance_triangle_trace_difference_sequence_tendsto N u hu z M hz k.val
    (Nat.le_of_lt_succ k.isLt)
  -- Match the empty preceding row at zero and the preceding finite index otherwise.
  cases k using Fin.cases with
  | zero =>
    refine (entrance_triangle_row_sum_sequence_tendsto N u hu z M hz 0).congr' ?_
    apply Eventually.of_forall
    intro n
    simp only [whittakerRowIncrement, Fin.val_zero, Finset.sum_of_isEmpty, sub_zero]
  | succ k =>
    have hk : k.succ.val ≠ 0 := Nat.succ_ne_zero _
    simp only [dite_eq_right hk] at h
    exact h

/-- In O'Connell `gmy`(3), evaluating the row-trace characteristic function
under the normalized triangular law gives the Givental integral divided by
the guarded zero-drift Whittaker value. -/
theorem entranceLaw_whittaker_characteristic (N : ℕ) (x a : TodaState N) :
    let f := fun z : TriangleCoordinates N =>
      Complex.exp (Complex.I * (↑(∑ k, a k * whittakerRowIncrement N x z k) : ℂ))
    let ψ := Classical.choose (existsUnique_whittaker_value N x).exists
    Integrable f (entranceLaw N x 1) ∧ Integrable (whittakerFourierIntegrand N x a) ∧
      (∫ z, f z ∂entranceLaw N x 1) = (∫ z, whittakerFourierIntegrand N x a z) / (ψ : ℂ) := by
  intro f ψ
  have hψ : whittaker_value N x ψ :=
    Classical.choose_spec (existsUnique_whittaker_value N x).exists
  have hcont : Continuous f := by
    have hphase : Continuous (fun z : TriangleCoordinates N =>
        ∑ k, a k * whittakerRowIncrement N x z k) :=
      continuous_finsetSum _ fun k _ => ((continuous_whittakerRowIncrement N k).comp
        (continuous_const.prodMk continuous_id)).const_mul _
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hphase).const_mul _)
  let : IsProbabilityMeasure (entranceLaw N x 1) := entranceLaw_probability N x 1 zero_lt_one
  -- The purely imaginary character is bounded by one.
  refine ⟨(integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z => ?_), integrable_whittaker_fourier N x a, ?_⟩
  · change ‖Complex.exp (Complex.I * (↑(∑ k, a k * whittakerRowIncrement N x z k) : ℂ))‖ ≤ 1
    simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, le_refl]
  · -- Substitute the accepted guarded density and combine its weight with the phase.
    have hm : Measurable (fun z =>
        (ENNReal.ofReal ψ)⁻¹ * entranceWeight N x 1 z) :=
      measurable_const.mul (measurable_entranceWeight N x 1)
    have hfinite : ∀ᵐ z ∂(volume : Measure (TriangleCoordinates N)),
        (ENNReal.ofReal ψ)⁻¹ * entranceWeight N x 1 z < ∞ := by
      apply ae_of_all
      intro z
      exact ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hψ.2.1))
        ENNReal.ofReal_lt_top
    rw [entranceLaw_one_density N x ψ hψ, integral_withDensity_eq_integral_toReal_smul hm hfinite]
    rw [div_eq_inv_mul, ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    have he : Complex.exp (-(whittakerEnergy N x z : ℂ)) =
        (Real.exp (-whittakerEnergy N x z) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hψ.2.1.le,
      entranceWeight, neg_one_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, whittakerFourierIntegrand,
      sub_eq_add_neg, Complex.exp_add, he, f]
    ring

/-- Along the Weyl starts of O'Connell `ae`, the normalized Givental
transform tends to one. The shifted triangle concentrates at the energy
minimum, where the limiting trace increments in the proof of `gmy`(3) vanish. -/
theorem tendsto_entrance_whittaker_ratio (N : ℕ) (a : TodaState N) :
    let x := fun n : ℕ => entranceRow N (n : ℝ)
    let f := fun n => whittakerFourierIntegrand N (x n) a
    let ψ := fun n => Classical.choose (existsUnique_whittaker_value N (x n)).exists
    (∀ n, Integrable (f n)) ∧
      Tendsto (fun n => (∫ z, f n z) / (ψ n : ℂ)) atTop (𝓝 1) := by
  intro x f ψ
  refine ⟨fun n => integrable_whittaker_fourier N (x n) a, ?_⟩
  obtain ⟨u, hu⟩ := exists_whittaker_energy_minimum N
  let μ := fun n => entranceLaw N (x n) 1
  let θ := fun n : ℕ => entranceShift N (n : ℝ)
  let ν := fun n => (μ n).map (θ n)
  let c := fun n (z : TriangleCoordinates N) =>
    Complex.exp (Complex.I * (↑(∑ k, a k * whittakerRowIncrement N (x n) z k) : ℂ))
  let z₀ := fun (p : ℕ × TriangleCoordinates N) => p.2 - (p.1 : ℝ) • entranceRho N
  let E := fun (p : ℕ × TriangleCoordinates N) => ‖c p.1 (z₀ p) - 1‖
  have hμ (n : ℕ) : IsProbabilityMeasure (μ n) := entranceLaw_probability _ _ _ zero_lt_one
  have hθ (n : ℕ) : Measurable (θ n) := (continuous_id.add continuous_const).measurable
  have hν (n : ℕ) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff (hθ n).aemeasurable).2 (hμ n)
  have hc (n : ℕ) : Continuous (c n) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun k _ => ((continuous_whittakerRowIncrement N k).comp
        (continuous_const.prodMk continuous_id)).const_mul (a k))).const_mul _)
  have hnorm (n : ℕ) (z : TriangleCoordinates N) : ‖c n z‖ = 1 := by
    simp only [c, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]
  have hE (n : ℕ) : Continuous (fun z => E (n, z)) := by
    have hz : Continuous (fun z : TriangleCoordinates N => z - (n : ℝ) • entranceRho N) :=
      continuous_id.sub continuous_const
    exact (((hc n).comp hz).sub continuous_const).norm
  -- The shifted trace increments converge jointly in the start and triangle.
  have htrace (k : Fin (N + 1)) :
      Tendsto (fun p => whittakerRowIncrement N (x p.1) (z₀ p) k)
        (atTop ×ˢ 𝓝 u) (𝓝 0) := by
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro p hp
    exact tendsto_whittakerRowIncrement_entrance N u hu (fun m => (p m).2)
      (fun m => ((p m).1 : ℝ)) (tendsto_snd.comp hp) k
  have hphase : Tendsto (fun p => ∑ k, a k * whittakerRowIncrement N (x p.1) (z₀ p) k)
      (atTop ×ˢ 𝓝 u) (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun k _ => tendsto_const_nhds.mul (htrace k))
  have hlim : Tendsto E (atTop ×ˢ 𝓝 u) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖) := by
      fun_prop
    simpa only [Function.comp_def, E, c, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, norm_zero]
      using hcont.continuousAt.tendsto.comp hphase
  -- Integrate the character error on the concentrating triangle laws.
  have herror := PathLaws.tendsto_integral_of_prod_tendsto_of_ball_compl u ν hν E 0 2
    (fun n => (hE n).measurable)
    (fun n z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans_eq (by rw [hnorm, norm_one]; norm_num))
    hlim (shifted_entranceLaw_ball_compl_tendsto_zero N u hu)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) herror
  let : IsProbabilityMeasure (μ n) := hμ n
  have hsub : (∫ z, c n z - 1 ∂μ n) = (∫ z, f n z) / (ψ n : ℂ) - 1 := by
    rw [integral_sub (entranceLaw_whittaker_characteristic N (x n) a).1 (integrable_const 1),
      (entranceLaw_whittaker_characteristic N (x n) a).2.2]
    simp only [integral_const, probReal_univ, one_smul, f, ψ]
  rw [← hsub]
  rw [integral_map (hθ n).aemeasurable (hE n).aestronglyMeasurable]
  simp only [E, z₀, θ, entranceShift, add_sub_cancel_right]
  exact norm_integral_le_integral_norm _

private theorem norm_gamma_one_sub_imaginary_le (s : ℝ) :
    ‖Complex.Gamma (1 - Complex.I * (s : ℂ))‖ ≤ 1 := by
  let z : ℂ := 1 - Complex.I * (s : ℂ)
  have hz : z.re = 1 := by simp [z]
  have hpos : 0 < z.re := hz.symm ▸ zero_lt_one
  -- In Euler's integral the complex power has modulus one on the positive axis.
  rw [Complex.Gamma_eq_integral hpos, Complex.GammaIntegral]
  calc
    _ ≤ ∫ y : ℝ in Ioi 0, ‖(Real.exp (-y) : ℂ) * (y : ℂ) ^ (z - 1)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ y : ℝ in Ioi 0, Real.exp (-y) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change ‖(Real.exp (-y) : ℂ) * (y : ℂ) ^ (z - 1)‖ = Real.exp (-y)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
        Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hy), Complex.sub_re, hz,
        Complex.one_re, sub_self, Real.rpow_zero, mul_one]
    _ = 1 := integral_exp_neg_Ioi_zero

private theorem norm_inv_gamma_imaginary_le (s : ℝ) :
    ‖(Complex.Gamma (Complex.I * (s : ℂ)))⁻¹‖ ≤ Real.exp (Real.pi * |s|) := by
  let z : ℂ := Complex.I * (s : ℂ)
  have hpos : 0 < (1 - z).re := by simp [z]
  have hg := Complex.Gamma_ne_zero_of_re_pos hpos
  -- Euler reflection expresses the reciprocal without dividing by the sine.
  have href : (Complex.Gamma z)⁻¹ =
      Complex.Gamma (1 - z) * (Complex.sin ((Real.pi : ℂ) * z) / Real.pi) := by
    rw [← inv_div, ← Complex.Gamma_mul_Gamma_one_sub, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel₀ hg, one_mul]
  have hangle : (Real.pi : ℂ) * z = ((Real.pi * s : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul]
    dsimp only [z]
    ring
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * z) / Real.pi‖ ≤ Real.exp (Real.pi * |s|) := by
    rw [hangle, Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_div, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos, Real.sinh_eq]
    apply (div_le_iff₀ Real.pi_pos).2
    have hpi : 1 < Real.pi := (by norm_num : (1 : ℝ) < 3).trans Real.pi_gt_three
    have hplus := Real.exp_pos (Real.pi * |s|)
    have hminus := Real.exp_pos (-(Real.pi * |s|))
    nlinarith only [hminus, hplus, mul_pos (sub_pos.mpr hpi) hplus]
  rw [href, norm_mul]
  simpa only [one_mul] using
    mul_le_mul (norm_gamma_one_sub_imaginary_le s) hsin (norm_nonneg _) zero_le_one

/-- Negating the spectral vector swaps the ordered Gamma factors of
O'Connell `sklyanin`. -/
theorem sklyaninDensity_neg (N : ℕ) (a : TodaState N) :
    sklyaninDensity N (-a) = sklyaninDensity N a := by
  unfold sklyaninDensity
  simp only [Pi.neg_apply, neg_sub_neg]
  apply congrArg (_ * ·)
  apply Finset.prod_comm'
  intro j k
  simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true, ne_comm]

/-- The reciprocal Gamma product in O'Connell `sklyanin` is continuous,
including its zeros on the spectral diagonals. -/
theorem continuous_sklyaninDensity (N : ℕ) : Continuous (sklyaninDensity N) := by
  unfold sklyaninDensity
  have hΓ := Complex.differentiable_one_div_Gamma.continuous
  exact (continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun k _ => hΓ.comp
    ((Complex.continuous_ofReal.comp ((continuous_apply j).sub
      (continuous_apply k))).const_mul _)).const_mul _

private theorem norm_sklyaninDensity_le (N : ℕ) (a : TodaState N) :
    ‖sklyaninDensity N a‖ ≤
      |(((2 * Real.pi : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ))⁻¹)| *
        Real.exp ((2 * Real.pi * ((N + 1 : ℕ) : ℝ) ^ 2) * ∑ j, |a j|) := by
  let A := 2 * Real.pi * ∑ j, |a j|
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcoord (j : Fin (N + 1)) : |a j| ≤ ∑ k, |a k| :=
    Finset.single_le_sum (fun k _ => abs_nonneg (a k)) (Finset.mem_univ j)
  -- Bound each difference by twice the sum of the absolute coordinates.
  have hfactor (j k : Fin (N + 1)) :
      ‖(Complex.Gamma (Complex.I * ((a j - a k : ℝ) : ℂ)))⁻¹‖ ≤ Real.exp A := by
    refine (norm_inv_gamma_imaginary_le _).trans (Real.exp_le_exp.mpr ?_)
    calc
      Real.pi * |a j - a k| ≤ Real.pi * (|a j| + |a k|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) Real.pi_pos.le
      _ ≤ A := by
        dsimp only [A]
        linarith only [mul_le_mul_of_nonneg_left (hcoord j) Real.pi_pos.le,
          mul_le_mul_of_nonneg_left (hcoord k) Real.pi_pos.le]
  simp only [sklyaninDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ _j : Fin (N + 1), ∏ _k : Fin (N + 1), Real.exp A := by
      apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      intro j _
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hfactor j k)).trans ?_
      exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
        (fun _ _ => Real.exp_nonneg _) (fun _ _ _ => Real.one_le_exp_iff.mpr hA)
    _ = _ := by
      simp only [← Real.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      dsimp only [A]
      ring

/-- The Gaussian in O’Connell `theta` makes the Sklyanin weight integrable. -/
theorem integrable_whittaker_spectral_weight (N : ℕ) (τ : PositiveTime) :
    Integrable (fun a => Real.exp (-(τ : ℝ) * (∑ j, (a j) ^ 2) / 2) * ‖sklyaninDensity N a‖) := by
  let C := 2 * Real.pi * ((N + 1 : ℕ) : ℝ) ^ 2
  let D := |(((2 * Real.pi : ℝ) ^ (N + 1) * ((N + 1).factorial : ℝ))⁻¹)|
  -- The accepted one-dimensional Gaussian bound gives a product majorant.
  let g := fun r : ℝ => Real.exp (-((τ : ℝ) / 2 * r ^ 2) + C * |r|)
  have hg : Integrable g :=
    integrable_qPlancherel_gaussian_linear ((τ : ℝ) / 2) C (div_pos τ.2 two_pos)
  have hmajor : Integrable (fun a : TodaState N => D * ∏ j, g (a j)) :=
    (Integrable.fintype_prod fun _ : Fin (N + 1) => hg).const_mul _
  have hprod (a : TodaState N) : Real.exp (-(τ : ℝ) * (∑ j, (a j) ^ 2) / 2) *
      Real.exp (C * ∑ j, |a j|) ≤ ∏ j, g (a j) := by
    rw [← Real.exp_add]
    simp only [g, ← Real.exp_sum]
    apply le_of_eq
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  have hgauss : Continuous (fun a : TodaState N =>
      Real.exp (-(τ : ℝ) * (∑ j, (a j) ^ 2) / 2)) := by fun_prop
  apply hmajor.mono' (hgauss.mul (continuous_sklyaninDensity N).norm).aestronglyMeasurable
  refine ae_of_all _ fun a => ?_
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ Real.exp (-(τ : ℝ) * (∑ j, (a j) ^ 2) / 2) * (D * Real.exp (C * ∑ j, |a j|)) :=
      mul_le_mul_of_nonneg_left (norm_sklyaninDensity_le N a) (Real.exp_nonneg _)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hprod a) (abs_nonneg _)

/-- The spectral integral in BCF `WMdef` is absolutely integrable at each fixed state. -/
theorem integrable_whittaker_entrance (N : ℕ) (τ : PositiveTime) (x : TodaState N) :
    Integrable (whittakerEntranceIntegrand N τ x) :=
  integrable_whittakerEntranceIntegrand N τ x

end
end KPZErgodicity.GridTail
