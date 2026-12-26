module

public import PathLaws.Brownian.MaximalTailAux
public import PathLaws.LastPassage.BrownianMelonLaw
public import PathLaws.Polymer.OCY.EnsemblePartition
public import PathLaws.Polymer.OCY.TodaSpectralEntranceDefs
public import PathLaws.Polymer.OCY.TodaEntranceCompactWeakLimit
public import PathLaws.Polymer.OCY.TodaFiniteStartObservedHistory

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

noncomputable section

/-- In O'Connell's triangular equations preceding Proposition `mf2`, the
bond terms cancel in the upper trace. The difference of its trace increment
and the lower trace increment is the scalar driver increment. -/
theorem rowLift_trace_increment (N : ℕ) (t : ℝ≥0) (x : TodaState (N + 1))
    (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))) (w : C(Iic t, ℝ))
    (s : Iic t) :
    (∑ j, rowLift (N + 1) t x p w s j) - (∑ j, x j) =
      ((∑ i, p s i) - ∑ i, p ⟨0, t.2⟩ i) + (w s - w ⟨0, t.2⟩) := by
  let F := Classical.choose (exists_toda_row_lift_path N)
  let o : Iic t := ⟨0, t.2⟩
  let D (v : Iic t) := Fin.snoc (α := fun _ => ℝ)
    (fun i => p v i - p o i) (w v - w o)
  let b (v : Iic t) (i : Fin (N + 1)) := Real.exp (F t x p w v i.succ - p v i)
  let d (v : Iic t) := Fin.snoc (α := fun _ => ℝ) (b v) 0 - Fin.cons 0 (b v)
  have h (j : Fin (N + 2)) :
      Integrable (fun v : Iic s.1 => d ⟨v.1, v.2.trans s.2⟩ j)
        (occupationTimeMeasure s.1) ∧
      F t x p w s j = x j + D s j +
        ∫ v : Iic s.1, d ⟨v.1, v.2.trans s.2⟩ j ∂occupationTimeMeasure s.1 :=
    (Classical.choose_spec (exists_toda_row_lift_path N)).2.2.2.1 t x p w s j
  -- The outgoing and incoming bond sums agree at every time.
  have hd (v : Iic t) : (∑ j, d v j) = 0 := by
    simp only [d, Pi.sub_apply, Finset.sum_sub_distrib, Fin.sum_snoc, Fin.sum_cons, add_zero,
      zero_add, sub_self]
  have hcancel : (∑ j, ∫ v : Iic s.1, d ⟨v.1, v.2.trans s.2⟩ j
      ∂occupationTimeMeasure s.1) = 0 := by
    rw [← integral_finsetSum _ (fun j _ => (h j).1)]
    simp only [hd, integral_zero]
  -- Sum the exact integral equations and evaluate the remaining free increments.
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (N + 2)))) rfl
    (fun j _ => (h j).2)
  simp only [Finset.sum_add_distrib, hcancel, add_zero] at hsum
  have hD : (∑ j, D s j) = ((∑ i, p s i) - ∑ i, p o i) + (w s - w o) := by
    simp only [D, Fin.sum_snoc, Finset.sum_sub_distrib]
  rw [← hD, ← chosen_toda_row_lift_eq N t x p w s]
  change (∑ j, F t x p w s j) - _ = ∑ j, D s j
  exact (congrArg (fun v : ℝ => v - ∑ j, x j) hsum).trans (add_sub_cancel_left _ _)

/-- The finite-start version of the trace calculation in the proof of
O'Connell `gmy`(3). Each row trace adds exactly the driver increments up to
that row, by `entranceForwardRows` and the integral equations preceding `mf2`. -/
theorem entranceForwardRows_trace (t : ℝ≥0) (x : (k : ℕ) → Fin (k + 1) → ℝ)
    (w : ℕ → C(Iic t, ℝ)) (hw : w 0 ⟨0, t.2⟩ = 0)
    (k : ℕ) (s : Iic t) :
    (∑ j, entranceForwardRows t x w k s j) - ∑ j, x k j =
      ∑ i : Fin (k + 1), (w i.val s - w i.val ⟨0, t.2⟩) := by
  induction k with
  | zero =>
    simp only [entranceForwardRows, ContinuousMap.coe_mk]
    change (∑ _ : Fin 1, (x 0 0 + w 0 s)) - (∑ j : Fin 1, x 0 j) =
      ∑ i : Fin 1, (w i.val s - w i.val ⟨0, t.2⟩)
    simp only [Fin.sum_univ_one, Fin.val_zero, hw, sub_zero, add_sub_cancel_left]
  | succ k ih =>
    let p := entranceForwardRows t x w k
    have hstart : p ⟨0, t.2⟩ = WithLp.toLp 2 (x k) := by
      cases k with
      | zero =>
        simp only [p, entranceForwardRows, ContinuousMap.coe_mk, hw, add_zero]
        congr 1
        exact funext fun i : Fin 1 => congrArg (x 0) (Subsingleton.elim 0 i)
      | succ l =>
        let q := entranceForwardRows t x w l
        change WithLp.toLp 2 (rowLift (l + 1) t (x (l + 1)) q (w (l + 1)) ⟨0, t.2⟩) = _
        rw [← chosen_toda_row_lift_eq l]
        rw [(Classical.choose_spec (exists_toda_row_lift_path l)).2.1]
    -- Subtract the initial lower row and telescope the differences.
    change (∑ j, rowLift (k + 1) t (x (k + 1)) p (w (k + 1)) s j) - _ = _
    rw [rowLift_trace_increment, hstart]
    change ((∑ i, p s i) - ∑ i, x k i) + _ = _
    rw [ih]
    exact (Fin.sum_univ_castSucc (fun i : Fin (k + 2) => w i.val s - w i.val ⟨0, t.2⟩)).symm

/-- The lower Whittaker–Doob path map of O'Connell `mf1`, in the
coordinates used by `finiteStartTrianglePath_weighted_law`. -/
def finiteStartLowerPath (N : ℕ) (t : ℝ≥0) (y : TodaState N) (v : InputPaths N) :
    C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) :=
  ⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
    (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
      (continuous_pi fun i => continuous_const.add
        ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩

/-- The lower path map in O'Connell `mf1` is measurable by time evaluation. -/
theorem measurable_finiteStartLowerPath (N : ℕ) (t : ℝ≥0) (y : TodaState N) :
    Measurable (finiteStartLowerPath N t y) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  apply (WithLp.measurable_toLp 2 (Fin (N + 1) → ℝ)).comp
  exact Measurable.of_eval fun i => measurable_const.add
    ((ContinuousMap.measurable_eval (0 + u.1)).comp (measurable_pi_apply i))

/-- The weighted lower driver law of O'Connell `mf1`, with the potential
integrability certificate of `row_lift_killing_factor_le_one`. -/
def finiteStartLowerDriverLaw (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (t : ℝ≥0) (y : TodaState N) (ψ : TodaState N → ℝ) : Measure (InputPaths N) :=
  (brownianInputLaw N W).withDensity (fun v =>
    have _h := (row_lift_killing_factor_le_one N t y v).1
    ENNReal.ofReal (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin N,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)))) *
      ψ (fun i => y i + v i t) / ψ y))

/-- The lower path and independent last driver supplied to the next lift
in O'Connell `mf2`, as in `finiteStartTrianglePath_succ`. -/
def finiteStartRowDrivers (N : ℕ) (t : ℝ≥0)
    (a : TriangleCoordinates (N + 1) × InputPaths (N + 1)) :
    C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × C(ℝ≥0, ℝ) :=
  let y := (triangleCoordinatesEquiv N).symm a.1
  (finiteStartTrianglePath N t y.2 y.1 (fun i => a.2 i.castSucc), a.2 (Fin.last (N + 1)))

/-- The lower path and last driver of O'Connell `mf2` are jointly measurable
by `measurable_finiteStartTrianglePath`. -/
theorem measurable_finiteStartRowDrivers (N : ℕ) (t : ℝ≥0) :
    Measurable (finiteStartRowDrivers N t) := by
  have hy := (triangleCoordinatesEquiv N).symm.measurable.comp
    (measurable_fst : Measurable (Prod.fst : TriangleCoordinates (N + 1) ×
      InputPaths (N + 1) → TriangleCoordinates (N + 1)))
  have hdriver : Measurable (fun a : TriangleCoordinates (N + 1) × InputPaths (N + 1) =>
      fun i : Fin (N + 1) => a.2 i.castSucc) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_snd
  have hp : Measurable (fun a : TriangleCoordinates (N + 1) × InputPaths (N + 1) =>
      finiteStartTrianglePath N t ((triangleCoordinatesEquiv N).symm a.1).2
        ((triangleCoordinatesEquiv N).symm a.1).1 (fun i => a.2 i.castSucc)) :=
    (measurable_finiteStartTrianglePath N t).comp (hy.snd.prodMk (hy.fst.prodMk hdriver))
  have hw : Measurable (fun a : TriangleCoordinates (N + 1) × InputPaths (N + 1) =>
      a.2 (Fin.last (N + 1))) := (measurable_pi_apply _).comp measurable_snd
  exact hp.prodMk hw

/-- The free terminal coordinates in O'Connell `mf2` are obtained by adjoining
the endpoint of the actual `finiteStartTrianglePath` of the preceding row. -/
def finiteStartTriangleEndpoint : (N : ℕ) → (t : ℝ≥0) →
    TodaState N → TriangleCoordinates N → InputPaths N → TriangleCoordinates N
  | 0, _, _, z, _ => z
  | N + 1, t, _, z, w =>
    let y := (triangleCoordinatesEquiv N).symm z
    let v := fun i : Fin (N + 1) => w i.castSucc
    triangleCoordinatesEquiv N (finiteStartTriangleEndpoint N t y.2 y.1 v,
      fun i => finiteStartTrianglePath N t y.2 y.1 v ⟨t, le_rfl⟩ i)

/-- Evaluating the free terminal coordinates of O'Connell `mf2` is measurable,
using `measurable_finiteStartTrianglePath` at every row. -/
theorem measurable_finiteStartTriangleEndpoint (N : ℕ) (t : ℝ≥0) :
    Measurable (fun a : TodaState N × TriangleCoordinates N × InputPaths N =>
      finiteStartTriangleEndpoint N t a.1 a.2.1 a.2.2) := by
  induction N with
  | zero => exact measurable_snd.fst
  | succ N ih =>
    let split := fun a : TodaState (N + 1) × TriangleCoordinates (N + 1) × InputPaths (N + 1) =>
      (((triangleCoordinatesEquiv N).symm a.2.1).2, ((triangleCoordinatesEquiv N).symm a.2.1).1,
        fun i : Fin (N + 1) => a.2.2 i.castSucc)
    have hs : Measurable split := by
      have h : Measurable (fun a : TodaState (N + 1) × TriangleCoordinates (N + 1) ×
          InputPaths (N + 1) => (triangleCoordinatesEquiv N).symm a.2.1) :=
        (triangleCoordinatesEquiv N).symm.measurable.comp measurable_snd.fst
      exact h.snd.prodMk (h.fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd.snd))
    exact (triangleCoordinatesEquiv N).measurable.comp ((ih.comp hs).prodMk
      ((WithLp.measurable_ofLp 2 _).comp ((ContinuousMap.measurable_eval _).comp
        ((measurable_finiteStartTrianglePath N t).comp hs))))

private theorem lintegral_finiteStart_split (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (x : TodaState (N + 1))
    (G : (TodaState N × TriangleCoordinates N) × (InputPaths N × C(ℝ≥0, ℝ)) → ℝ≥0∞)
    (hG : Measurable G) :
    let ν := (entranceLaw (N + 1) x 1).map (fun z => ((triangleCoordinatesEquiv N).symm z).2)
    (∫⁻ a, G (((triangleCoordinatesEquiv N).symm a.1).swap,
        (fun i => a.2 i.castSucc, a.2 (Fin.last (N + 1))))
      ∂(entranceLaw (N + 1) x 1).prod (brownianInputLaw (N + 1) W)) =
    ∫⁻ y, ∫⁻ b, ∫⁻ a, G ((y, a.1), (a.2, b))
      ∂(entranceLaw N y 1).prod (brownianInputLaw N W) ∂W.toMeasure ∂ν := by
  intro ν
  let ψ := fun y => Classical.choose (existsUnique_whittaker_value N y).exists
  let r := Classical.choose (existsUnique_whittaker_value (N + 1) x).exists
  have hψ (y) : whittaker_value N y (ψ y) := Classical.choose_spec
    (existsUnique_whittaker_value N y).exists
  have hr : whittaker_value (N + 1) x r := Classical.choose_spec
    (existsUnique_whittaker_value (N + 1) x).exists
  obtain ⟨_, _, _, _, hν⟩ := entrance_triangle_disintegration N x ψ hψ r hr
  obtain ⟨κ, hκ, hκlaw, hsplit⟩ := entrance_triangle_drivers_disintegration N W x ψ hψ r hr
  let : IsMarkovKernel κ := hκ
  let : IsProbabilityMeasure (entranceLaw (N + 1) x 1) :=
    entranceLaw_probability _ _ _ zero_lt_one
  have hσ : Measure.map (fun a : TriangleCoordinates (N + 1) × InputPaths (N + 1) =>
      (((triangleCoordinatesEquiv N).symm a.1).swap,
        (fun i : Fin (N + 1) => a.2 i.castSucc, a.2 (Fin.last (N + 1)))))
      ((entranceLaw (N + 1) x 1).prod (brownianInputLaw (N + 1) W)) =
        (ν.compProd κ).prod ((brownianInputLaw N W).prod W.toMeasure) := by
    rw [show ν = _ from hν]
    exact hsplit
  -- Split the initial triangle and expose the independent last driver.
  rw [← lintegral_map hG (by fun_prop), hσ, lintegral_prod _ hG.aemeasurable,
    Measure.lintegral_compProd hG.lintegral_prod_right']
  apply lintegral_congr
  intro y
  rw [← hκlaw y]
  let H := fun a : (TriangleCoordinates N × InputPaths N) × C(ℝ≥0, ℝ) =>
    G ((y, a.1.1), (a.1.2, a.2))
  have hH : Measurable H := hG.comp (by fun_prop)
  have hG' : Measurable (fun a : TriangleCoordinates N × (InputPaths N × C(ℝ≥0, ℝ)) =>
      G ((y, a.1), a.2)) := hG.comp (by fun_prop)
  rw [← lintegral_prod _ hG'.aemeasurable,
    ← (measurePreserving_prodAssoc (κ y) (brownianInputLaw N W) W.toMeasure).map_eq,
    lintegral_map hG' MeasurableEquiv.prodAssoc.measurable]
  exact lintegral_prod_symm' H hH

/-- The lower process and last driver can be tested jointly in the recursion
of O'Connell `mf2`. This uses `entrance_triangle_drivers_disintegration` and
`finiteStartTrianglePath_weighted_law`. -/
theorem finiteStartRowDrivers_lintegral (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure) (t : ℝ≥0)
    (x : TodaState (N + 1)) (ψ : TodaState N → ℝ)
    (hψ : ∀ y, whittaker_value N y (ψ y))
    (G : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × C(ℝ≥0, ℝ) → ℝ≥0∞)
    (hG : Measurable G) :
    let ν := (entranceLaw (N + 1) x 1).map
      (fun z => ((triangleCoordinatesEquiv N).symm z).2)
    (∫⁻ a, G (finiteStartRowDrivers N t a)
      ∂((entranceLaw (N + 1) x 1).prod (brownianInputLaw (N + 1) W))) =
      ∫⁻ y, ∫⁻ b, G (finiteStartLowerPath N t y b.1, b.2)
        ∂((finiteStartLowerDriverLaw N W t y ψ).prod W.toMeasure) ∂ν := by
  intro ν
  let H := fun b : (TodaState N × TriangleCoordinates N) × (InputPaths N × C(ℝ≥0, ℝ)) =>
    G (finiteStartTrianglePath N t b.1.1 b.1.2 b.2.1, b.2.2)
  have hH : Measurable H := hG.comp (((measurable_finiteStartTrianglePath N t).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.fst))).prodMk
      measurable_snd.snd)
  change (∫⁻ a : TriangleCoordinates (N + 1) × InputPaths (N + 1),
      H (((triangleCoordinatesEquiv N).symm a.1).swap,
      (fun i => a.2 i.castSucc, a.2 (Fin.last (N + 1)))) ∂_) = _
  rw [lintegral_finiteStart_split N W x H hH]
  apply lintegral_congr
  intro y
  let L := finiteStartLowerDriverLaw N W t y ψ
  let : IsProbabilityMeasure L :=
    (toda_doob_weighted_initial_and_zero_cylinder N W hW ψ hψ t y).2.1
  let S := finiteStartLowerPath N t y
  let p := fun a : TriangleCoordinates N × InputPaths N => finiteStartTrianglePath N t y a.1 a.2
  have hp : Measurable p :=
    (measurable_finiteStartTrianglePath N t).comp (measurable_const.prodMk measurable_id)
  have hS := measurable_finiteStartLowerPath N t y
  have hrow : ((entranceLaw N y 1).prod (brownianInputLaw N W)).map p = L.map S :=
    (finiteStartTrianglePath_weighted_law N W hW ψ hψ t y).2
  change _ = ∫⁻ a, (G ∘ Prod.map S id) a ∂L.prod W.toMeasure
  rw [lintegral_prod_symm' _ (hG.comp (hS.prodMap measurable_id))]
  apply lintegral_congr
  intro b
  have htest : Measurable (fun q => G (q, b)) := hG.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ a, G (p a, b) ∂_) = ∫⁻ a, G (S a, b) ∂L
  -- The fixed last-driver test can be evaluated under either lower path law.
  rw [← lintegral_map htest hp, hrow, lintegral_map htest hS]

/-- The lower history in the successor step of O'Connell `mf2` retains its
conditional free triangle when the independent last driver is adjoined.
The initial split is `entrance_triangle_drivers_disintegration`. -/
theorem finiteStartRowDrivers_triangle_lintegral (N : ℕ) (t : ℝ≥0)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (x : TodaState (N + 1))
    (κ : Kernel (TodaState N) (TriangleCoordinates N)) [IsMarkovKernel κ]
    (hκ : ∀ y, κ y = entranceLaw N y 1)
    (ih : ∀ y : TodaState N,
      let Q := ((entranceLaw N y 1).prod (brownianInputLaw N W)).map
        (fun a => (finiteStartTrianglePath N t y a.1 a.2,
          finiteStartTriangleEndpoint N t y a.1 a.2))
      Q = (Q.map Prod.fst).compProd (κ.comap
        (fun p i => p ⟨t, le_rfl⟩ i)
        ((WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval _))))
    (G : (C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × C(ℝ≥0, ℝ)) ×
      TriangleCoordinates N → ℝ≥0∞) (hG : Measurable G) :
    let ν := (entranceLaw (N + 1) x 1).prod (brownianInputLaw (N + 1) W)
    let L := fun a : TriangleCoordinates (N + 1) × InputPaths (N + 1) =>
      let y := (triangleCoordinatesEquiv N).symm a.1
      finiteStartTriangleEndpoint N t y.2 y.1 (fun i => a.2 i.castSucc)
    (∫⁻ a, G (finiteStartRowDrivers N t a, L a) ∂ν) =
      ∫⁻ a, ∫⁻ z, G (finiteStartRowDrivers N t a, z)
        ∂entranceLaw N (fun i => (finiteStartRowDrivers N t a).1 ⟨t, le_rfl⟩ i) 1 ∂ν := by
  intro ν L
  let R := C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))
  let e := fun (p : R) i => p ⟨t, le_rfl⟩ i
  have he : Measurable e := (WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval _)
  let S := (TodaState N × TriangleCoordinates N) × (InputPaths N × C(ℝ≥0, ℝ))
  let p := fun a : S => finiteStartTrianglePath N t a.1.1 a.1.2 a.2.1
  let z := fun a : S => finiteStartTriangleEndpoint N t a.1.1 a.1.2 a.2.1
  have hm : Measurable (fun a : S => (a.1.1, a.1.2, a.2.1)) := by fun_prop
  have hp : Measurable p := (measurable_finiteStartTrianglePath N t).comp hm
  have hz : Measurable z := (measurable_finiteStartTriangleEndpoint N t).comp hm
  let H := fun a : S => G ((p a, a.2.2), z a)
  let J := fun a : S => ∫⁻ u, G ((p a, a.2.2), u) ∂κ (e (p a))
  have hH : Measurable H := hG.comp ((hp.prodMk measurable_snd.snd).prodMk hz)
  have hJ : Measurable J := (hG.comp ((hp.comp measurable_fst).prodMk
    measurable_fst.snd.snd |>.prodMk measurable_snd)).lintegral_kernel_prod_right'
      (κ := κ.comap (e ∘ p) (he.comp hp))
  simp_rw [← hκ]
  -- Test the two measures after the same split, holding the last driver fixed.
  change (∫⁻ a, H (((triangleCoordinatesEquiv N).symm a.1).swap,
      (fun i => a.2 i.castSucc, a.2 (Fin.last (N + 1)))) ∂ν) =
    ∫⁻ a, J (((triangleCoordinatesEquiv N).symm a.1).swap,
      (fun i => a.2 i.castSucc, a.2 (Fin.last (N + 1)))) ∂ν
  rw [lintegral_finiteStart_split N W x H hH, lintegral_finiteStart_split N W x J hJ]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro b
  let q := fun a : TriangleCoordinates N × InputPaths N =>
    (finiteStartTrianglePath N t y a.1 a.2, finiteStartTriangleEndpoint N t y a.1 a.2)
  have hq : Measurable q := ((measurable_finiteStartTrianglePath N t).prodMk
    (measurable_finiteStartTriangleEndpoint N t)).comp (measurable_const.prodMk measurable_id)
  let g := fun a : R × TriangleCoordinates N => G ((a.1, b), a.2)
  have hg : Measurable g := hG.comp (by fun_prop)
  let j := fun p : R => ∫⁻ u, G ((p, b), u) ∂κ (e p)
  have hj : Measurable j := hg.lintegral_kernel_prod_right' (κ := κ.comap e he)
  let : IsProbabilityMeasure (entranceLaw N y 1) := entranceLaw_probability _ _ _ zero_lt_one
  change (∫⁻ a, g (q a) ∂_) = ∫⁻ a, j ((Prod.fst ∘ q) a) ∂_
  rw [← lintegral_map hg hq, ← lintegral_map hj (measurable_fst.comp hq),
    ← Measure.map_map measurable_fst hq]
  exact (congrArg (fun μ => ∫⁻ a, g a ∂μ) (ih y)).trans (Measure.lintegral_compProd hg)

/-- Proposition `mf1` of O'Connell for finite upper histories and an arbitrary
joint terminal test. The actual hidden history is evaluated by
`toda_finite_start_hidden_history` and commuted through the normalized link
by `row_link_finite_tower`. -/
theorem exists_toda_finite_start_joint_terminal_history (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (hW : IsBrownianReal (fun t w => w t) W.toMeasure) :
    let U := TodaState (N + 1)
    let V := TodaState N
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh N)
    let F := Classical.choose (exists_toda_row_lift_path N)
    let S := finiteStartLowerPath N
    let M := fun (t : ℝ≥0) (z : U × V) =>
      (finiteStartLowerDriverLaw N W t z.2 ψ).prod W.toMeasure
    let X := fun (t : ℝ≥0) (z : U × V) (b : InputPaths N × C(ℝ≥0, ℝ)) (u : Iic t) =>
      (F t z.1 (S t z.2 b.1) (scalarArc 0 t b.2) u, fun i => S t z.2 b.1 u i)
    ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((entranceLaw (N + 1) x 1).map
        (fun z => ((triangleCoordinatesEquiv N).symm z).2)).map (fun y => (x, y))) ∧
      ∀ (x : U) (l : List (ℝ≥0 × (U → ℝ≥0∞))), (∀ p ∈ l, Measurable p.2) →
        ∀ (g : U × V → ℝ≥0∞), Measurable g →
        let t := (l.map Prod.fst).sum
        let A := fun z b =>
          rowLinkPastProduct (fun r => (X t z b ⟨min r t, min_le_right _ _⟩).1) 0 l
        (∫⁻ z, ∫⁻ b, A z b * g (X t z b ⟨t, le_rfl⟩) ∂M t z ∂Λ x) =
          ∫⁻ z, ∫⁻ b, A z b * (∫⁻ y, g y ∂Λ (X t z b ⟨t, le_rfl⟩).1) ∂M t z ∂Λ x := by
  intro U V ψ F S M X
  let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin N W hW)
  have hψ : ∀ y, whittaker_value N y (ψ y) :=
    (Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh N)).2.1
  obtain ⟨Ψ, _, hΨ, K, _, _, Λ, hmarkov, hΛ, hinter⟩ :=
    exists_toda_row_link_kernel_equality N W hW
  let : IsMarkovKernel Λ := hmarkov
  have hlink (x : U) : Λ x = ((entranceLaw (N + 1) x 1).map
      (fun z => ((triangleCoordinatesEquiv N).symm z).2)).map (fun y => (x, y)) := by
    obtain ⟨_, _, _, _, hlast⟩ := entrance_triangle_disintegration N x ψ hψ (Ψ x) (hΨ x)
    rw [hlast]
    exact hΛ x
  have hfst (x : U) : (Λ x).map Prod.fst = Measure.dirac x := by
    let : IsProbabilityMeasure (entranceLaw (N + 1) x 1) :=
      entranceLaw_probability (N + 1) x 1 zero_lt_one
    have hm : Measurable (fun z : TriangleCoordinates (N + 1) =>
        ((triangleCoordinatesEquiv N).symm z).2) :=
      (triangleCoordinatesEquiv N).symm.measurable.snd
    have hp : Measurable (fun y : V => (x, y)) := measurable_const.prodMk measurable_id
    rw [hlink x, Measure.map_map measurable_fst hp]
    let : IsProbabilityMeasure ((entranceLaw (N + 1) x 1).map
        (fun z => ((triangleCoordinatesEquiv N).symm z).2)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    change Measure.map (fun _ : V => x) _ = _
    simp only [Measure.map_const, measure_univ, one_smul]
  refine ⟨Λ, hmarkov, hlink, ?_⟩
  intro x l hl g hg t A
  let G := fun y => ∫⁻ z, g z ∂Λ y
  have hG : Measurable G := hg.lintegral_kernel
  obtain ⟨_, hhidden⟩ := toda_finite_start_hidden_history N W hW
  -- Test the terminal function and its link average under the same mixed lift.
  calc
    _ = ∫⁻ z, rowLinkHiddenTower P g l z ∂Λ x :=
      lintegral_congr fun z => hhidden z l hl _ hg
    _ = rowLinkObservableTower K G l x :=
      row_link_finite_tower Λ P K hfst hinter g hg l hl x
    _ = ∫⁻ z, rowLinkHiddenTower P (fun b => G b.1) l z ∂Λ x :=
      (row_link_observed_tower Λ P K hfst hinter l hl G hG x).symm
    _ = _ := lintegral_congr fun z => (hhidden z l hl _ (hG.comp measurable_fst)).symm

private theorem observation_schedule {U : Type*} [MeasurableSpace U]
    (t r : ℝ≥0) (hrt : r ≤ t) (s : Finset ℝ≥0) (hs : ∀ u ∈ s, r ≤ u ∧ u ≤ t)
    (f : ℝ≥0 → U → ℝ≥0∞) (hf : ∀ u, Measurable (f u)) :
    ∃ l : List (ℝ≥0 × (U → ℝ≥0∞)), (∀ p ∈ l, Measurable p.2) ∧
      (l.map Prod.fst).sum = t - r ∧
      ∀ path : ℝ≥0 → U, rowLinkPastProduct path r l = ∏ u ∈ s, f u (path u) := by
  classical
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · let u := s.min' hne
      have hu : u ∈ s := Finset.min'_mem s hne
      obtain ⟨hru, hut⟩ := hs u hu
      obtain ⟨l, hl, ht, hp⟩ := ih (s.erase u) (Finset.erase_ssubset hu) u hut
        (fun v hv => ⟨Finset.min'_le s v (Finset.mem_of_mem_erase hv),
          (hs v (Finset.mem_of_mem_erase hv)).2⟩)
      refine ⟨(u - r, fun _ => 1) :: (0, f u) :: l, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact measurable_const
        · exact hf _
        · exact hl _ hp
      · simp only [List.map_cons, List.sum_cons, zero_add, ht]
        rw [add_comm, tsub_add_tsub_cancel hut hru]
      · intro path
        simp only [rowLinkPastProduct, one_mul, add_zero, add_tsub_cancel_of_le hru, hp]
        exact Finset.mul_prod_erase s (fun v => f v (path v)) hu
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨[(t - r, fun _ => 1)], by simp, by simp, by simp [rowLinkPastProduct]⟩

/-- The finite upper histories in O'Connell `mf1` determine finite measures on
the entire compact upper path, by `eq_of_finset_eval_map_eq_on_dense`. -/
theorem toda_compact_measure_eq_of_histories (N : ℕ) (t : ℝ≥0)
    (μ ν : Measure C(Iic t, EuclideanSpace ℝ (Fin (N + 1))))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (l : List (ℝ≥0 × (TodaState N → ℝ≥0∞))), (∀ p ∈ l, Measurable p.2) →
      (l.map Prod.fst).sum = t →
      (∫⁻ p, rowLinkPastProduct (fun r i => p ⟨min r t, min_le_right _ _⟩ i) 0 l ∂μ) =
        ∫⁻ p, rowLinkPastProduct (fun r i => p ⟨min r t, min_le_right _ _⟩ i) 0 l ∂ν) :
    μ = ν := by
  classical
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense μ ν univ dense_univ
  intro s
  let ev := fun p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) => fun u : s => p u.1.1
  have hev : Measurable ev := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  let : IsFiniteMeasure (μ.map ev) := Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure (ν.map ev) := Measure.isFiniteMeasure_map _ _
  -- Determine the finite coordinate laws on measurable rectangles.
  have hr (B : s → Set (EuclideanSpace ℝ (Fin (N + 1))))
      (hB : ∀ i, MeasurableSet (B i)) : (μ.map ev) (Set.pi univ B) = (ν.map ev) (Set.pi univ B) := by
    let q : s → ℝ≥0 := fun i => i.1.1.1
    have hq : Function.Injective q := fun _ _ he => Subtype.ext (Subtype.ext (Subtype.ext he))
    let f : ℝ≥0 → TodaState N → ℝ≥0∞ := fun r =>
      if hr : ∃ i, q i = r then (B (Classical.choose hr)).indicator (fun _ => 1) ∘ WithLp.toLp 2
      else fun _ => 1
    have hf (r : ℝ≥0) : Measurable (f r) := by
      unfold f
      split
      · exact (measurable_const.indicator (hB _)).comp (WithLp.measurable_toLp 2 _)
      · exact measurable_const
    let S := Finset.univ.image q
    obtain ⟨l, hl, ht, hp⟩ := observation_schedule t 0 zero_le S
      (fun r hr => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; exact ⟨zero_le, i.1.1.2⟩) f hf
    have htest (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))) :
        rowLinkPastProduct (fun r i => p ⟨min r t, min_le_right _ _⟩ i) 0 l =
          (Set.pi univ B).indicator (fun _ => 1) (ev p) := by
      have hfac (i : s) : f (q i) (fun j => p ⟨min (q i) t, min_le_right _ _⟩ j) =
          (B i).indicator (fun _ => 1) (ev p i) := by
        have hi : ∃ j, q j = q i := ⟨i, rfl⟩
        have hc : Classical.choose hi = i := hq (Classical.choose_spec hi)
        have hmin : min (q i) t = q i := min_eq_left i.1.1.2
        simp only [f, dite_eq_left hi, hc, Function.comp_apply, hmin, WithLp.toLp_ofLp]
        rfl
      rw [hp, Finset.prod_image (fun _ _ _ _ he => hq he)]
      simp_rw [hfac]
      by_cases he : ev p ∈ Set.pi univ B
      · simp [Set.mem_univ_pi.mp he]
      · obtain ⟨i, hi⟩ : ∃ i, ev p i ∉ B i := by simpa [Set.mem_univ_pi] using he
        rw [Set.indicator_of_notMem he]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    have hm : MeasurableSet (Set.pi univ B) := MeasurableSet.univ_pi hB
    simpa only [htest, ← lintegral_map (measurable_const.indicator hm) hev,
      lintegral_indicator_fun_one hm] using h l hl (by simpa using ht)
  apply ext_of_generate_finite
    (Set.pi univ '' Set.pi univ (fun _ : s => {A | MeasurableSet A}))
    generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨B, hB, rfl⟩
    exact hr B (fun i => hB i (mem_univ i))
  · simpa using hr (fun _ => univ) (fun _ => MeasurableSet.univ)

end
end PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY PathLaws.Polymer.SemiDiscrete

noncomputable section

private theorem measurable_ocy_readout (N : ℕ) (τ : PositiveTime) (T : OCYTransform N) :
    Measurable (fun B : InputPaths N => fun j => T.1 B j τ) := by
  -- Coordinate evaluation preserves measurability of the geometric transform.
  apply Measurable.of_eval
  intro j
  exact (ContinuousMap.measurable_eval τ).comp
    ((measurable_pi_apply j).comp (measurable_ocy_transform_provider N T))

private theorem measurable_neg_rows (N : ℕ) :
    Measurable (fun B : InputPaths N => fun i => -B i) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).neg

/-- The negated-input readout is measurable by
`measurable_ocy_transform_provider`. -/
theorem measurable_ocy_negated_readout (N : ℕ) (τ : PositiveTime) (T : OCYTransform N) :
    Measurable (fun B : InputPaths N => fun j => T.1 (fun i => -B i) j τ) :=
  (measurable_ocy_readout N τ T).comp (measurable_neg_rows N)

/-- The independent standard Wiener rows retain their law under the negation
by `brownian_coordinate_law_eq` and `Measure.pi_map_pi`. -/
private theorem brownianInputLaw_map_neg (N : ℕ) :
    (brownianInputLaw N PathLaws.DL.standardWienerPathLaw).map
      (fun B : InputPaths N => fun i => -B i) =
    brownianInputLaw N PathLaws.DL.standardWienerPathLaw := by
  -- Uniqueness of the continuous Brownian law identifies the reflected path law.
  let W := PathLaws.DL.standardWienerPathLaw
  let Wneg := W.map (fun w => -w)
  have hWneg : ProbabilityTheory.IsBrownianReal (fun t w => w t)
      (Wneg : Measure C(ℝ≥0, ℝ)) :=
    PathLaws.brownian_continuousPath_map _ _ PathLaws.DL.standardWienerPathLaw_isBrownian.neg
  have hW := PathLaws.Provider.brownian_coordinate_law_eq Wneg W hWneg
    PathLaws.DL.standardWienerPathLaw_isBrownian
  have hneg : (W : Measure C(ℝ≥0, ℝ)).map (fun w => -w) = W :=
    congrArg (fun q : ProbabilityMeasure C(ℝ≥0, ℝ) => (q : Measure C(ℝ≥0, ℝ))) hW
  -- The finite product map reflects all independent rows.
  change (Measure.pi fun _ : Fin (N + 1) => (W : Measure C(ℝ≥0, ℝ))).map _ = _
  rw [Measure.pi_map_pi (fun _ => (measurable_neg :
    Measurable (fun w : C(ℝ≥0, ℝ) => -w)).aemeasurable)]
  simp only [hneg, brownianInputLaw, W]

/-- Brownian sign symmetry preserves the zero-drift time-marginal law
of the OCY transform, using `brownian_coordinate_law_eq`. -/
theorem ocy_negated_readout_map_eq (N : ℕ) (τ : PositiveTime) (T : OCYTransform N) :
    let P := brownianInputLaw N PathLaws.DL.standardWienerPathLaw
    P.map (fun B : InputPaths N => fun j => T.1 (fun i => -B i) j τ) =
      P.map (fun B : InputPaths N => fun j => T.1 B j τ) := by
  -- Factor the readout through the law-preserving negation of the inputs.
  change Measure.map ((fun (B : InputPaths N) j => T.1 B j τ) ∘
      (fun (B : InputPaths N) i => -B i)) _ = _
  rw [← Measure.map_map (measurable_ocy_readout N τ T) (measurable_neg_rows N),
    brownianInputLaw_map_neg]

private theorem ocyBrownianEnvironment_apply (N : ℕ) (B : InputPaths N) (i : Fin (N + 1))
    (t : ℝ≥0) : ocyBrownianEnvironment N B (i.1 : ℤ) t = B i t := by
  have hi : Fin.ofNat (N + 1) i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  simp only [ocyBrownianEnvironment, ContinuousMap.coe_mk, Int.toNat_natCast, hi]
  congr 1
  exact Subtype.ext (max_eq_left t.2)

/-- The last coordinate in the proof of BCF `OConYorFluctThm` recovers the
partition. Apply the full-vector reflection of `remsym` via `ocy_transform_sym`
and read the corresponding first coordinate with
`ocy_first_curve_eq_log_zSd_provider`. The separate marginal transport uses
Brownian sign symmetry in `ocy_negated_readout_map_eq`. -/
theorem ocyPartition_eq_exp_neg_last_ae (N : ℕ) (τ : PositiveTime) (T : OCYTransform N) :
    ∀ᵐ B ∂brownianInputLaw N PathLaws.DL.standardWienerPathLaw,
      ocyPartition N τ B = Real.exp (-T.1 (fun i => -B i) (Fin.last N) τ) := by
  -- Evaluate each row at zero and combine the finitely many pins.
  have hzero : ∀ᵐ B ∂brownianInputLaw N PathLaws.DL.standardWienerPathLaw,
      ∀ i, B i 0 = 0 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (μ := fun _ : Fin (N + 1) =>
      (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) i).quasiMeasurePreserving.ae
      PathLaws.DL.standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero
  filter_upwards [hzero] with B hB
  -- On the actual polymer rows the environment agrees with the one-sided paths.
  have henv (i : Fin (N + 1)) : ocyBrownianEnvironment N B (i.1 : ℤ) 0 = 0 := by
    exact (ocyBrownianEnvironment_apply N B i 0).trans (hB i)
  have hrows : negatedRows N (ocyBrownianEnvironment N B) = fun i => -B i := by
    funext i
    apply ContinuousMap.ext
    intro t
    exact congrArg Neg.neg (ocyBrownianEnvironment_apply N B i t)
  -- Reflect the complete vector on this same environment, then read its last coordinate.
  have hs := congrArg (fun η : EnsemblePaths N => η (Fin.last N) τ)
    (ocy_transform_sym N T (reversedRows N (ocyBrownianEnvironment N B)))
  rw [reverseNegateInput_reversedRows, hrows] at hs
  have hs' : T.1 (fun i => -B i) (Fin.last N) τ =
      -T.1 (reversedRows N (ocyBrownianEnvironment N B)) 0 τ := by
    simpa only [reverseNegate, Fin.rev_last, ContinuousMap.neg_apply] using hs
  obtain ⟨hpos, hfirst⟩ := ocy_first_curve_eq_log_zSd_provider N T
    (ocyBrownianEnvironment N B) henv τ
  rw [hs', neg_neg, hfirst, Real.exp_log hpos]
  rfl

end
end KPZErgodicity.GridTail
