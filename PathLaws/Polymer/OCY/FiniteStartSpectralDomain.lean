module

public import PathLaws.Polymer.OCY.TodaSpectralEntrance
public import PathLaws.Polymer.OCY.TodaRowLiftTimeDerivative
public import PathLaws.Brownian.FiniteTransitionDensities
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace PathLaws.Polymer.OCY

noncomputable section

private theorem brownian_endpoint_density_le (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (t : ℝ≥0) (ht : 0 < t) (x : TodaState N) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      (brownianInputLaw N W).map (fun w i => x i + w i t) ≤ C • (volume : Measure (TodaState N)) := by
  classical
  let Y (i : Fin (N + 1)) (w : C(ℝ≥0, ℝ)) := x i + w t
  let b := ENNReal.ofReal (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹
  have hY (i : Fin (N + 1)) : Measurable (Y i) :=
    measurable_const.add (ContinuousMap.measurable_eval t)
  have hmap (i : Fin (N + 1)) : W.toMeasure.map (Y i) = gaussianReal (x i) t := by
    have hlaw := (hW.hasLaw_eval t).map_eq
    let e := fun r : ℝ => x i + r
    have he : Measurable e := measurable_const.add measurable_id
    change Measure.map (e ∘ fun w : C(ℝ≥0, ℝ) => w t) _ = _
    rw [← Measure.map_map he (ContinuousMap.measurable_eval t), hlaw]
    change (gaussianReal 0 t).map (fun r => x i + r) = _
    rw [gaussianReal_map_const_add, zero_add]
  let D (i : Fin (N + 1)) (y : ℝ) := gaussianPDFReal (x i) t y
  have hb (i : Fin (N + 1)) (y : ℝ) :
      D i y ≤ (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ :=
    PathLaws.BridgeDisintegrationAux.gaussianPDFReal_le_normalizer (x i) t y
  have hprod :
      Measure.pi (fun i => gaussianReal (x i) t) =
        (volume : Measure (TodaState N)).withDensity (fun y => ENNReal.ofReal (∏ i, D i (y i))) := by
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
    let g := fun i => (s i).indicator (D i)
    have hg (i : Fin (N + 1)) : Integrable (g i) :=
      (integrable_gaussianPDFReal _ _).indicator (hs i)
    have hpos (i : Fin (N + 1)) (y : ℝ) : 0 ≤ g i y :=
      indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _
    have hi : (univ.pi s).indicator (fun p => ENNReal.ofReal (∏ i, D i (p i))) =
        (fun p => ENNReal.ofReal (∏ i, g i (p i))) := by
      funext p
      simp only [g, Set.indicator_apply, Set.mem_pi, mem_univ, forall_const,
        Finset.prod_ite_zero, Finset.mem_univ, apply_ite, ENNReal.ofReal_zero]
      split_ifs <;> rfl
    change (∫⁻ y, (univ.pi s).indicator (fun p => ENNReal.ofReal (∏ i, D i (p i))) y
      ∂Measure.pi fun _ => (volume : Measure ℝ)) = _
    rw [hi, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hg)
      (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => hpos i (y i)),
      integral_fintype_prod_eq_prod,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hpos i))]
    exact Finset.prod_congr rfl fun i _ => by
      rw [ofReal_integral_eq_lintegral_ofReal (hg i) (ae_of_all _ (hpos i)),
        gaussianReal_of_var_ne_zero _ ht.ne', withDensity_apply _ (hs i),
        ← lintegral_indicator (hs i)]
      congr 1
      funext y
      simp only [g, indicator_apply, gaussianPDF_def, D, apply_ite, ENNReal.ofReal_zero]
      split_ifs <;> rfl
  refine ⟨b ^ (N + 1), ENNReal.pow_lt_top ENNReal.ofReal_lt_top, ?_⟩
  change (Measure.pi fun _ => W.toMeasure).map (fun w i => Y i (w i)) ≤ _
  rw [Measure.pi_map_pi (fun i => (hY i).aemeasurable)]
  simp_rw [hmap]
  rw [hprod, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun y => by
    change ENNReal.ofReal (∏ i, D i (y i)) ≤ b ^ (N + 1)
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod (fun i (_ : i ∈ Finset.univ) => ENNReal.ofReal_le_ofReal (hb i (y i))))

/-- A derivation of a detail omitted in O'Connell `gmy`: the finite-start Whittaker–Doob endpoint
has an integrable and square-integrable Lebesgue density after removing its
terminal Whittaker factor. This uses `finiteStartTrianglePath_weighted_law`
and the Brownian bound on the killed marginal. -/
theorem finiteStart_endpoint_spectral_domain (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (t : ℝ≥0) (ht : 0 < t) (x : TodaState N) :
    let ψ := fun y => Classical.choose (existsUnique_whittaker_value N y).exists
    let P := (entranceLaw N x 1).prod (brownianInputLaw N W)
    let f := fun a => fun i => finiteStartTrianglePath N t x a.1 a.2 ⟨t, le_rfl⟩ i
    ∃ r : TodaState N → ℝ, Integrable r ∧ MemLp r 2 volume ∧ (∀ y, 0 ≤ r y) ∧
      Integrable (fun y => r y * ψ y) ∧
      P.map f = (volume : Measure (TodaState N)).withDensity
        (fun y => ENNReal.ofReal (r y * ψ y)) := by
  intro ψ P f
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_continuous_whittaker_values N
  have hψ (y : TodaState N) : whittaker_value N y (ψ y) :=
    Classical.choose_spec (existsUnique_whittaker_value N y).exists
  have hψc : Continuous ψ := by
    have he : ψ = Ψ := funext fun y => (existsUnique_whittaker_value N y).unique (hψ y) (hΨ y)
    rw [he]
    exact hΨc
  let B := brownianInputLaw N W
  let Y := fun (w : InputPaths N) (i : Fin (N + 1)) => x i + w i t
  let V := fun (s : ℝ) (w : InputPaths N) =>
    ∑ i : Fin N, Real.exp ((x i.succ + w i.succ s.toNNReal) -
      (x i.castSucc + w i.castSucc s.toNNReal))
  let q := fun w : InputPaths N =>
    have _h : IntervalIntegrable (fun s => V s w) volume 0 (t : ℝ) :=
      (row_lift_killing_factor_le_one N t x w).1
    ENNReal.ofReal (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), V s w)) / ψ x)
  let Q := B.withDensity q
  let ν := Q.map Y
  let v : Measure (TodaState N) := volume
  let b := ENNReal.ofReal (ψ x)⁻¹
  have hY : Measurable Y := by fun_prop
  have hq : Measurable q := by
    have hV : Continuous (fun w : InputPaths N × ℝ => V w.2 w.1) := by
      dsimp only [V]
      fun_prop
    have hs : Measurable (fun w => ∫ s : ℝ in 0..(t : ℝ), V s w) := by
      simp only [intervalIntegral.integral_of_le t.coe_nonneg]
      exact (hV.stronglyMeasurable.integral_prod_right').measurable
    exact (hs.neg.exp.div_const _).ennreal_ofReal
  have hb (w : InputPaths N) : q w ≤ b :=
    ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (row_lift_killing_factor_le_one N t x w).2.2 (hψ x).2.1.le).trans_eq (one_div _))
  have hQ : Q ≤ b • B := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ hb)
  let : IsFiniteMeasure (b • B) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have hB : IsFiniteMeasure Q := isFiniteMeasure_of_le _ hQ
  have hν : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  obtain ⟨C, hC, hdom⟩ := brownian_endpoint_density_le N W hW t ht x
  have hc : b * C < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC
  have hνdom : ν ≤ (b * C) • v := by
    have h := Measure.map_mono hQ hY
    rw [Measure.map_smul b hY.aemeasurable] at h
    refine h.trans ?_
    intro s
    simp only [Measure.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdom s) zero_le
  have hac : ν ≪ v := (Measure.absolutelyContinuous_of_le hνdom).trans Measure.smul_absolutelyContinuous
  let d := ν.rnDeriv v
  let r := fun y => (d y).toReal
  have hrm : Measurable r := (ν.measurable_rnDeriv v).ennreal_toReal
  have hri : Integrable r v := Measure.integrable_toReal_rnDeriv
  have hrd : ENNReal.ofReal ∘ r =ᵐ[v] d :=
    (Measure.rnDeriv_ne_top ν v).mono fun y hy => ENNReal.ofReal_toReal hy
  -- The density is integrable because the killed measure is finite. Its
  -- boundedness relative to volume also makes its square integrable.
  have hbound : d ≤ᵐ[v] fun _ => b * C := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv v)
    intro s hs _
    calc
      _ = ν s := by rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq _ _ hac]
      _ ≤ _ := by simpa only [setLIntegral_const, Measure.smul_apply, smul_eq_mul] using hνdom s
  have hr₂ : MemLp r 2 v := by
    apply (memLp_two_iff_integrable_sq hrm.aestronglyMeasurable).2
    apply (hri.const_mul ((b * C).toReal)).mono' (hrm.pow_const _).aestronglyMeasurable
    filter_upwards [hbound] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hc.ne hy) ENNReal.toReal_nonneg
  -- Evaluate the accepted compact path law, then carry the terminal Whittaker
  -- weight through the endpoint map.
  let R := fun y => ENNReal.ofReal (ψ y)
  have hR : Measurable R := hψc.measurable.ennreal_ofReal
  have hpath := (finiteStartTrianglePath_weighted_law N W hW ψ hψ t x).2
  let e := fun (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))) i => p ⟨t, le_rfl⟩ i
  have he : Measurable e := (WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval _)
  have hf : Measurable (fun a : TriangleCoordinates N × InputPaths N =>
      finiteStartTrianglePath N t x a.1 a.2) :=
    (measurable_finiteStartTrianglePath N t).comp (measurable_const.prodMk measurable_id)
  have he' : Measurable (fun w : InputPaths N =>
      (⟨fun u => WithLp.toLp 2 (fun i : Fin (N + 1) => x i + w i (0 + u.1)),
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
          continuous_const.add ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (N + 1))))) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    apply (WithLp.measurable_toLp 2 _).comp
    exact Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval (0 + u.1)).comp (measurable_pi_apply i))
  have hweighted : P.map f = (Q.withDensity (R ∘ Y)).map Y := by
    have h := congrArg (Measure.map e) hpath
    rw [Measure.map_map he hf, Measure.map_map he he'] at h
    change P.map f = _ at h
    simp only [Function.comp_def, e, ContinuousMap.coe_mk, WithLp.ofLp_toLp, zero_add] at h
    rw [show Q = B.withDensity q from rfl, ← withDensity_mul B hq (hR.comp hY), h]
    congr 1
    apply withDensity_congr_ae
    apply ae_of_all
    intro w
    change ENNReal.ofReal (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), V s w)) * ψ (Y w) / ψ x) =
      q w * R (Y w)
    rw [mul_div_right_comm, ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) (hψ x).2.1.le)]
  have hmap : (Q.withDensity (R ∘ Y)).map Y = ν.withDensity R := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hY hs, withDensity_apply _ (hY hs), withDensity_apply _ hs,
      setLIntegral_map hs hR hY]
    rfl
  have hlaw : P.map f = v.withDensity (fun y => ENNReal.ofReal (r y * ψ y)) := by
    rw [hweighted, hmap, ← Measure.withDensity_rnDeriv_eq _ _ hac,
      ← withDensity_mul _ (ν.measurable_rnDeriv v) hR]
    apply withDensity_congr_ae
    filter_upwards [hrd] with y hy
    change d y * R y = ENNReal.ofReal (r y * ψ y)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact congrArg (· * R y) hy.symm
  let : IsProbabilityMeasure (entranceLaw N x 1) := entranceLaw_probability N x 1 zero_lt_one
  have hf' : Measurable f := he.comp hf
  let : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf'.aemeasurable).2 inferInstance
  have hd (y : TodaState N) : 0 ≤ r y * ψ y :=
    mul_nonneg ENNReal.toReal_nonneg (hψ y).2.1.le
  have hm : Measurable (fun y => ENNReal.ofReal (r y * ψ y)) :=
    (hrm.mul hψc.measurable).ennreal_ofReal
  have htotal : (∫⁻ y, ENNReal.ofReal (r y * ψ y) ∂v) = 1 := by
    calc
      _ = (v.withDensity (fun y => ENNReal.ofReal (r y * ψ y))) univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := by rw [← hlaw, measure_univ]
  refine ⟨r, hri, hr₂, fun _ => ENNReal.toReal_nonneg, ?_, hlaw⟩
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by rw [htotal]; exact ENNReal.one_ne_top)
  exact hi.congr (ae_of_all _ fun y => ENNReal.toReal_ofReal (hd y))


open KPZErgodicity.GridTail RowLiftAux

private theorem finiteStartTriangleEndpoint_eq_forward (N : ℕ) (t : ℝ≥0)
    (x : TodaState N) (z : TriangleCoordinates N) (f : InputPaths N)
    (X : (j : ℕ) → Fin (j + 1) → ℝ) (w : ℕ → C(Iic t, ℝ))
    (hx : ∀ j (hj : j ≤ N) i, X j i = triangleEntry N x z ⟨j, Nat.lt_succ_of_le hj⟩ i)
    (hw : ∀ j (hj : j ≤ N), w j = scalarArc 0 t (f ⟨j, Nat.lt_succ_of_le hj⟩))
    (k : Fin N) (i : Fin (k.val + 1)) :
    finiteStartTriangleEndpoint N t x z f ⟨k, i⟩ =
      entranceForwardRows t X w k.val ⟨t, le_rfl⟩ i := by
  induction N with
  | zero => exact k.elim0
  | succ N ih =>
    let y := (triangleCoordinatesEquiv N).symm z
    let v : InputPaths N := fun j => f j.castSucc
    have hxl (j : ℕ) (hj : j ≤ N) (i : Fin (j + 1)) :
        X j i = triangleEntry N y.2 y.1 ⟨j, Nat.lt_succ_of_le hj⟩ i := by
      rw [hx j (hj.trans (Nat.le_succ N)) i, ← (triangleCoordinatesEquiv N).apply_symm_apply z]
      exact triangleEntry_coordinate_split N x y.1 y.2 ⟨j, Nat.lt_succ_of_le hj⟩ i
    have hwl (j : ℕ) (hj : j ≤ N) : w j = scalarArc 0 t (v ⟨j, Nat.lt_succ_of_le hj⟩) :=
      hw j (hj.trans (Nat.le_succ N))
    revert i
    refine Fin.lastCases ?_ (fun k => ?_) k
    · intro i
      simp only [finiteStartTriangleEndpoint, triangleCoordinatesEquiv_top, Fin.val_last]
      exact congrArg (fun p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) => p ⟨t, le_rfl⟩ i)
        (entranceForwardRows_eq_finiteStartTrianglePath N t y.2 y.1 v X w hxl hwl).symm
    · intro i
      simp only [finiteStartTriangleEndpoint, triangleCoordinatesEquiv_lower, Fin.val_castSucc]
      exact ih y.2 y.1 v hxl hwl k i

private def finiteStartTerminalTriangle (N : ℕ) (τ : PositiveTime) (x : TodaState N)
    (z : TriangleCoordinates N) (f : InputPaths N) : TodaState N × TriangleCoordinates N :=
  let t := τ.1.toNNReal
  (fun i => finiteStartTrianglePath N t x z f ⟨t, le_rfl⟩ i, finiteStartTriangleEndpoint N t x z f)

private theorem finiteStartTerminalTriangle_trace_difference (N : ℕ) (τ : PositiveTime)
    (x : TodaState N) (z : TriangleCoordinates N) (f : InputPaths N)
    (hf : ∀ i, f i 0 = 0) (k : Fin (N + 1)) :
    let y := finiteStartTerminalTriangle N τ x z f
    whittakerRowIncrement N y.1 y.2 k =
      whittakerRowIncrement N x z k + f k τ.1.toNNReal := by
  intro y
  let t := τ.1.toNNReal
  let X : (j : ℕ) → Fin (j + 1) → ℝ := fun j i =>
    if hj : j ≤ N then triangleEntry N x z ⟨j, Nat.lt_succ_of_le hj⟩ i else 0
  let w : ℕ → C(Iic t, ℝ) := fun j =>
    if hj : j ≤ N then scalarArc 0 t (f ⟨j, Nat.lt_succ_of_le hj⟩) else 0
  have hX (j : ℕ) (hj : j ≤ N) (i : Fin (j + 1)) :
      X j i = triangleEntry N x z ⟨j, Nat.lt_succ_of_le hj⟩ i := dite_eq_left hj
  have hw (j : ℕ) (hj : j ≤ N) : w j = scalarArc 0 t (f ⟨j, Nat.lt_succ_of_le hj⟩) :=
    dite_eq_left hj
  have hw0 : w 0 ⟨0, t.2⟩ = 0 := by
    simp only [hw 0 (Nat.zero_le N), scalarArc, ContinuousMap.coe_mk, zero_add, sub_self]
  have hentry (l : Fin (N + 1)) (i : Fin (l.1 + 1)) :
      triangleEntry N y.1 y.2 l i = entranceForwardRows t X w l.1 ⟨t, le_rfl⟩ i := by
    revert i
    refine Fin.lastCases ?_ (fun l => ?_) l
    · intro i
      simp only [triangleEntry, Fin.val_last, lt_self_iff_false, dite_false, y, finiteStartTerminalTriangle]
      rw [entranceForwardRows_eq_finiteStartTrianglePath N t x z f X w hX hw]
      rfl
    · intro i
      simp only [triangleEntry, Fin.val_castSucc, dite_eq_left l.isLt, y, finiteStartTerminalTriangle]
      exact finiteStartTriangleEndpoint_eq_forward N t x z f X w hX hw l i
  -- The cancellation of bond terms gives a sum of the first driver increments.
  have hrow (l : Fin (N + 1)) :
      (∑ i : Fin (l.1 + 1), triangleEntry N y.1 y.2 l i) -
        (∑ i : Fin (l.1 + 1), triangleEntry N x z l i) =
        ∑ i : Fin (l.1 + 1), f ⟨i.1, i.isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt_succ l.isLt))⟩ t := by
    simp_rw [hentry l, ← hX l.1 (Nat.le_of_lt_succ l.isLt)]
    refine (entranceForwardRows_trace t X w hw0 l.1 ⟨t, le_rfl⟩).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.1 ≤ N := (Nat.le_of_lt_succ i.isLt).trans (Nat.le_of_lt_succ l.isLt)
    simp only [hw i.1 hi, scalarArc, ContinuousMap.coe_mk, zero_add, hf, sub_zero]
  -- Subtract consecutive row traces, with the empty preceding trace at the bottom.
  let trace := fun (p : TodaState N × TriangleCoordinates N) (l : Fin (N + 1)) =>
    ∑ i : Fin (l.1 + 1), triangleEntry N p.1 p.2 l i
  let sumDrivers := fun l : Fin (N + 1) =>
    ∑ i : Fin (l.1 + 1), f ⟨i.1, i.isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt_succ l.isLt))⟩ t
  have htr (l : Fin (N + 1)) : trace y l - trace (x, z) l = sumDrivers l := hrow l
  cases k using Fin.cases with
  | zero =>
    have hs : sumDrivers 0 = f 0 t :=
      Fin.sum_univ_one (fun i : Fin 1 => f ⟨i.1, i.isLt.trans_le (Nat.succ_le_succ (Nat.zero_le N))⟩ t)
    have h := sub_eq_iff_eq_add'.mp ((htr 0).trans hs)
    simpa only [whittakerRowIncrement, trace, t, Fin.val_zero, Finset.sum_of_isEmpty, sub_zero] using h
  | succ k =>
    have hs : sumDrivers k.succ = sumDrivers k.castSucc + f k.succ t :=
      Fin.sum_univ_castSucc (fun i : Fin (k.val + 2) => f
        ⟨i.1, i.isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt_succ k.succ.isLt))⟩ t)
    change trace y k.succ - trace y k.castSucc =
      trace (x, z) k.succ - trace (x, z) k.castSucc + f k.succ t
    linarith only [(htr k.succ).trans hs, htr k.castSucc]

private def terminalTriangleCharacter (N : ℕ) (a : TodaState N)
    (p : TodaState N × TriangleCoordinates N) : ℂ :=
  Complex.exp (Complex.I * (↑(∑ k, a k * whittakerRowIncrement N p.1 p.2 k) : ℂ))

private theorem continuous_terminalTriangleCharacter (N : ℕ) (a : TodaState N) :
    Continuous (terminalTriangleCharacter N a) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_finsetSum _ fun k _ =>
      (continuous_whittakerRowIncrement N k).const_mul (a k))).const_mul _)

private theorem norm_terminalTriangleCharacter (N : ℕ) (a : TodaState N)
    (p : TodaState N × TriangleCoordinates N) : ‖terminalTriangleCharacter N a p‖ = 1 := by
  simp only [terminalTriangleCharacter, Complex.norm_exp, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]

private theorem integral_brownian_endpoint_character (N : ℕ) (τ : PositiveTime)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (hW : IsBrownianReal (fun t w => w t) W.toMeasure)
    (a : TodaState N) :
    let P := brownianInputLaw N W
    let c := fun f : InputPaths N => Complex.exp (Complex.I * (↑(∑ k, a k * f k τ.1.toNNReal) : ℂ))
    Integrable c P ∧ (∫ f, c f ∂P) = (Real.exp (-(τ : ℝ) * (∑ k, (a k) ^ 2) / 2) : ℂ) := by
  intro P c
  refine ⟨?_, ?_⟩
  · have hc : Continuous c := by fun_prop
    exact (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun f => by
      simp only [c, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, le_refl])
  let t := τ.1.toNNReal
  let g := fun (k : Fin (N + 1)) (w : C(ℝ≥0, ℝ)) => Complex.exp ((a k : ℂ) * (w t : ℂ) * Complex.I)
  have hprod (f : InputPaths N) :
      Complex.exp (Complex.I * (↑(∑ k, a k * f k t) : ℂ)) = ∏ k, g k (f k) := by
    simp only [g, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  have hscalar (k : Fin (N + 1)) :
      (∫ w, g k w ∂W.toMeasure) = Complex.exp (-((τ : ℝ) : ℂ) * (a k : ℂ) ^ 2 / 2) := by
    let c := fun x : ℝ => Complex.exp ((a k : ℂ) * (x : ℂ) * Complex.I)
    have hc : Continuous c := by fun_prop
    calc
      _ = ∫ x, c x ∂gaussianReal 0 t := (hW.hasLaw_eval t).integral_comp hc.aestronglyMeasurable
      _ = charFun (gaussianReal 0 t) (a k) := (charFun_apply_real _).symm
      _ = _ := by
        rw [charFun_gaussianReal, Real.coe_toNNReal _ τ.2.le]
        push_cast
        ring_nf
  simp_rw [c, show τ.1.toNNReal = t from rfl, hprod]
  change (∫ f, ∏ k, g k (f k) ∂Measure.pi fun _ : Fin (N + 1) => W.toMeasure) = _
  rw [integral_fintype_prod_eq_prod, Complex.ofReal_exp]
  simp_rw [hscalar, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, ← Finset.mul_sum]

private theorem finiteStart_endpoint_characteristic (N : ℕ) (τ : PositiveTime)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x a : TodaState N) :
    let P := (entranceLaw N x 1).prod (brownianInputLaw N W)
    let μ := P.map (fun w : TriangleCoordinates N × InputPaths N =>
      (finiteStartTerminalTriangle N τ x w.1 w.2).1)
    let C := fun y =>
      have _h := integrable_whittaker_fourier N y a
      (∫ z, whittakerFourierIntegrand N y a z) /
        ((Classical.choose (existsUnique_whittaker_value N y).exists : ℝ) : ℂ)
    Integrable C μ ∧
      (∫ y, C y ∂μ) = C x * (Real.exp (-(τ : ℝ) * (∑ j, (a j)^2) / 2) : ℂ) := by
  intro P μ C
  let t := τ.1.toNNReal
  let e := fun (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))) i => p ⟨t, le_rfl⟩ i
  have he : Measurable e := (WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval _)
  let D := fun w : TriangleCoordinates N × InputPaths N =>
    (finiteStartTrianglePath N t x w.1 w.2, finiteStartTriangleEndpoint N t x w.1 w.2)
  have hD : Measurable D := ((measurable_finiteStartTrianglePath N t).prodMk
    (measurable_finiteStartTriangleEndpoint N t)).comp (measurable_const.prodMk measurable_id)
  let Q := P.map D
  obtain ⟨κ, hκm, hκ, hQ⟩ := finiteStartTrianglePath_triangle_compProd N W hW t
  let : IsMarkovKernel κ := hκm
  let : IsProbabilityMeasure (entranceLaw N x 1) := entranceLaw_probability _ _ _ zero_lt_one
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have hcomp : Q = (Q.map Prod.fst).compProd (κ.comap e he) := hQ x
  let G := fun b : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × TriangleCoordinates N =>
    terminalTriangleCharacter N a (e b.1, b.2)
  have hG : Measurable G := (continuous_terminalTriangleCharacter N a).measurable.comp
    ((he.comp measurable_fst).prodMk measurable_snd)
  have hi : Integrable G Q := (integrable_const (1 : ℝ)).mono' hG.aestronglyMeasurable
    (ae_of_all _ fun b => (norm_terminalTriangleCharacter N a (e b.1, b.2)).le)
  have hK : Integrable G ((Q.map Prod.fst).compProd (κ.comap e he)) := hcomp ▸ hi
  -- Condition on the full upper path and evaluate its terminal Whittaker fiber.
  have hcond (p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))) :
      (∫ z, G (p, z) ∂(κ.comap e he) p) = C (e p) := by
    change (∫ z, terminalTriangleCharacter N a (e p, z) ∂κ (e p)) = _
    rw [hκ]
    exact (entranceLaw_whittaker_characteristic N (e p) a).2.2
  have hμ : (Q.map Prod.fst).map e = μ := by
    change ((P.map D).map Prod.fst).map e = μ
    rw [Measure.map_map measurable_fst hD, Measure.map_map he (measurable_fst.comp hD)]
    rfl
  have hCi : Integrable (C ∘ e) (Q.map Prod.fst) :=
    hK.integral_compProd.congr (ae_of_all _ hcond)
  have hCm : StronglyMeasurable C := by
    have hCe : (fun y => ∫ z, terminalTriangleCharacter N a (y, z) ∂κ y) = C := by
      funext y
      rw [hκ]
      exact (entranceLaw_whittaker_characteristic N y a).2.2
    rw [← hCe]
    exact (continuous_terminalTriangleCharacter N a).stronglyMeasurable
      |>.integral_kernel_prod_right' (κ := κ)
  have hCim : Integrable C μ :=
    hμ ▸ (integrable_map_measure hCm.aestronglyMeasurable he.aemeasurable).2 hCi
  refine ⟨hCim, ?_⟩
  -- The trace increment is the starting trace plus the Brownian increment.
  let c := fun w : InputPaths N => Complex.exp (Complex.I * (↑(∑ k, a k * w k t) : ℂ))
  let H := fun z : TriangleCoordinates N => terminalTriangleCharacter N a (x, z)
  have hp : ∀ᵐ w ∂brownianInputLaw N W, ∀ i, w i 0 = 0 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (μ := fun _ : Fin (N + 1) => W.toMeasure) i)
      |>.quasiMeasurePreserving.ae hW.eval_zero_ae_eq_zero
  have hsplit : (fun w => G (D w)) =ᵐ[P] fun w => H w.1 * c w.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp] with w hw
    have hphase (k : Fin (N + 1)) :=
      finiteStartTerminalTriangle_trace_difference N τ x w.1 w.2 hw k
    change terminalTriangleCharacter N a (finiteStartTerminalTriangle N τ x w.1 w.2) = _
    simp only [terminalTriangleCharacter, hphase, H, c, t, mul_add, Finset.sum_add_distrib,
      Complex.ofReal_add, mul_add, Complex.exp_add]
  -- The starting triangle and the Brownian rows are independent.
  have hc := integral_brownian_endpoint_character N τ W hW a
  calc
    _ = ∫ p, C (e p) ∂Q.map Prod.fst := hμ ▸
      integral_map he.aemeasurable hCm.aestronglyMeasurable
    _ = ∫ p, ∫ z, G (p, z) ∂(κ.comap e he) p ∂Q.map Prod.fst :=
      integral_congr_ae (ae_of_all _ fun p => (hcond p).symm)
    _ = ∫ b, G b ∂Q := (Measure.integral_compProd hK).symm.trans
      (congrArg (fun m => ∫ b, G b ∂m) hcomp.symm)
    _ = ∫ w, G (D w) ∂P := integral_map hD.aemeasurable hG.aestronglyMeasurable
    _ = _ := by
      rw [integral_congr_ae hsplit]
      change (∫ w, H w.1 * c w.2 ∂(entranceLaw N x 1).prod (brownianInputLaw N W)) = _
      rw [integral_prod_mul, show (∫ z, H z ∂entranceLaw N x 1) = C x from
        (entranceLaw_whittaker_characteristic N x a).2.2, hc.2]

/-- The finite-start version of the transform in O'Connell `gmy`(3). One
square-integrable density works for all spectral parameters. The finite-start
phase is the product of its initial Givental ratio and the Brownian Gaussian. -/
theorem exists_finiteStart_whittaker_transform (N : ℕ) (τ : PositiveTime)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : TodaState N) :
    let ψ := fun y => Classical.choose (existsUnique_whittaker_value N y).exists
    let J := fun (y a : TodaState N) =>
      have _h := integrable_whittaker_fourier N y a
      ∫ z, whittakerFourierIntegrand N y a z
    let μ := ((entranceLaw N x 1).prod (brownianInputLaw N W)).map
      (fun w : TriangleCoordinates N × InputPaths N =>
        fun i => finiteStartTrianglePath N τ.1.toNNReal x w.1 w.2 ⟨τ.1.toNNReal, le_rfl⟩ i)
    ∃ r : TodaState N → ℝ, Integrable r ∧ MemLp r 2 volume ∧ (∀ y, 0 ≤ r y) ∧
      Integrable (fun y => r y * ψ y) ∧
      μ = (volume : Measure (TodaState N)).withDensity (fun y => ENNReal.ofReal (r y * ψ y)) ∧
      ∀ a : TodaState N, Integrable (fun y => (r y : ℂ) * J y a) ∧
        (∫ y, (r y : ℂ) * J y a) =
          (J x a / (ψ x : ℂ)) * (Real.exp (-(τ : ℝ) * (∑ j, (a j)^2) / 2) : ℂ) := by
  intro ψ J μ
  obtain ⟨r, hri, hr₂, hr, hriψ, hμ⟩ := finiteStart_endpoint_spectral_domain N W hW
    τ.1.toNNReal (Real.toNNReal_pos.mpr τ.2) x
  change μ = (volume : Measure (TodaState N)).withDensity
    (fun y => ENNReal.ofReal (r y * ψ y)) at hμ
  refine ⟨r, hri, hr₂, hr, hriψ, hμ, ?_⟩
  intro a
  let C := fun y => J y a / (ψ y : ℂ)
  have hψ (y : TodaState N) : 0 < ψ y :=
    (Classical.choose_spec (existsUnique_whittaker_value N y).exists).2.1
  obtain ⟨hi, h⟩ := finiteStart_endpoint_characteristic N τ W hW x a
  change Integrable C μ at hi
  change (∫ y, C y ∂μ) = _ at h
  have hd : AEMeasurable (fun y => ENNReal.ofReal (r y * ψ y)) volume :=
    hriψ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have htop : ∀ᵐ y ∂(volume : Measure (TodaState N)), ENNReal.ofReal (r y * ψ y) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  -- Removing the Whittaker factor in the density cancels the denominator.
  have hcancel (y : TodaState N) :
      (ENNReal.ofReal (r y * ψ y)).toReal • C y = (r y : ℂ) * J y a := by
    rw [ENNReal.toReal_ofReal (mul_nonneg (hr y) (hψ y).le), Complex.real_smul, Complex.ofReal_mul]
    have hne : (ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hψ y).ne'
    dsimp only [C]
    rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hne]
  rw [hμ] at hi h
  rw [integrable_withDensity_iff_integrable_smul₀' hd htop] at hi
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd htop] at h
  exact ⟨hi.congr (ae_of_all _ hcancel), (integral_congr_ae (ae_of_all _ hcancel)).symm.trans h⟩


/-- The finite-start endpoint measures used with O'Connell `gmy`(3) converge
on bounded continuous tests. Evaluate the compact entrance limit
`finiteStartTrianglePath_product_integral_tendsto` at the terminal time. -/
theorem finiteStart_endpoint_test_tendsto (N : ℕ) (τ : PositiveTime)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (T : OCYTransform N) (g : BoundedContinuousFunction (TodaState N) ℝ) :
    let t := τ.1.toNNReal
    let P := brownianInputLaw N W
    let μ := fun n : ℕ => ((entranceLaw N (entranceRow N (n : ℝ)) 1).prod P).map
      (fun w : TriangleCoordinates N × InputPaths N =>
        fun i => finiteStartTrianglePath N t (entranceRow N (n : ℝ)) w.1 w.2 ⟨t, le_rfl⟩ i)
    let ν := P.map (fun B : InputPaths N => fun i => T.1 B i τ)
    (∀ n, Integrable g (μ n)) ∧ Integrable g ν ∧
      Tendsto (fun n => ∫ y, g y ∂μ n) atTop (𝓝 (∫ y, g y ∂ν)) := by
  intro t P μ ν
  have ht : (t : ℝ) = τ.1 := Real.coe_toNNReal _ τ.2.le
  let q : Icc τ.1 (t : ℝ) := ⟨τ.1, le_rfl, ht.ge⟩
  let G := g.compContinuous ⟨fun p : C(Icc τ.1 (t : ℝ), TodaState N) => p q,
    continuous_eval_const q⟩
  have hc : rowClamp t τ.1 = ⟨t, le_rfl⟩ := by
    exact Subtype.ext (NNReal.eq ((rowClamp_elapsed t τ.1 τ.2.le ht.ge).trans ht.symm))
  have hF (n : ℕ) : Measurable (fun w : TriangleCoordinates N × InputPaths N =>
      fun i => finiteStartTrianglePath N t (entranceRow N (n : ℝ)) w.1 w.2 ⟨t, le_rfl⟩ i) :=
    ((WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval _)).comp
      ((measurable_finiteStartTrianglePath N t).comp (measurable_const.prodMk measurable_id))
  have hT : Measurable (fun B : InputPaths N => fun i => T.1 B i τ) :=
    (Measurable.of_eval fun i => (ContinuousMap.measurable_eval τ).comp
      (measurable_pi_apply i)).comp (measurable_ocy_transform_provider N T)
  -- Pull each endpoint integral back through the two measurable readouts.
  obtain ⟨u, hu⟩ := exists_whittaker_energy_minimum N
  obtain ⟨hi, hj, hl⟩ := finiteStartTrianglePath_product_integral_tendsto N t τ.1 τ.2
    u hu W hW T G
  have hGn (n : ℕ) (w : TriangleCoordinates N × InputPaths N) :
      G (entranceCompactPath N t τ.1
        (finiteStartTrianglePath N t (entranceRow N (n : ℝ)) w.1 w.2)) =
      g (fun i => finiteStartTrianglePath N t (entranceRow N (n : ℝ)) w.1 w.2 ⟨t, le_rfl⟩ i) := by
    change g (fun i => finiteStartTrianglePath N t (entranceRow N (n : ℝ)) w.1 w.2
      (rowClamp t τ.1) i) = _
    rw [hc]
  have hGT (w : InputPaths N) : G (ocyCompactPath N t τ.1 τ.2 (T.1 w)) =
      g (fun i => T.1 w i τ) := rfl
  simp only [hGn, hGT] at hi hj hl
  refine ⟨fun n => (integrable_map_measure g.continuous.aestronglyMeasurable
    (hF n).aemeasurable).2 (hi n), (integrable_map_measure g.continuous.aestronglyMeasurable
    hT.aemeasurable).2 hj, ?_⟩
  simpa only [μ, ν, integral_map (hF _).aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hT.aemeasurable g.continuous.aestronglyMeasurable] using hl

end
end PathLaws.Polymer.OCY
