module

public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericVelocityIntervalMass
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericDeviationLimsup
public import KPZErgodicity.Main.StationaryPolymerDeviations.FiniteCaseAux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZErgodicity

universe u

/-- The one-time marginal in `Qb-LDP` follows from the mesh law in
`is_generic_polymer_family`. -/
theorem generic_polymer_one_time_mesh
    (γ : AppendixCExtension.Gamma) (Q : GenericPolymerFamily)
    (hQ : is_generic_polymer_family γ Q) (t : AppendixC.PositiveReal) :
    ∃ (τ : Fin 2 → Set.Iic t.1) (hτ : StrictMono τ),
      (τ 0).1 = 0 ∧ (τ 1).1 = t.1 ∧
      (Q t.1 0).toMeasure.map (fun X => fun i : Fin 1 => X (τ i.castSucc)) =
        volume.withDensity (fun u => ENNReal.ofReal
          (genericPolymerMeshDensity γ t.1 0 1 τ hτ u)) := by
  -- Choose the mesh with times zero and t.
  let τ : Fin 2 → Set.Iic t.1 := Fin.cons ⟨0, t.2.le⟩ (fun _ => ⟨t.1, le_rfl⟩)
  have hτ : StrictMono τ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [τ]
    exact t.2
  refine ⟨τ, hτ, rfl, rfl, ?_⟩
  -- Read the single coordinate from the defining finite-mesh law.
  exact (hQ t.1 0).2 1 τ hτ rfl

/-- The one-time interval mass is the integral of the mesh density, as in
`Qb-LDP` and the defining law `is_generic_polymer_family`. -/
theorem generic_polymer_interval_mass
    (γ : AppendixCExtension.Gamma) (Q : GenericPolymerFamily)
    (hQ : is_generic_polymer_family γ Q) (t : AppendixC.PositiveReal) (mu nu : ℝ) :
    genericVelocityIntervalMass Q t mu nu =
      ∫⁻ x in Set.Icc (mu * t.1) (nu * t.1),
        ENNReal.ofReal (genericPolymerDensity γ 0 t.1 t.2 x 0) := by
  obtain ⟨τ, hτ, hzero, hlast, hlaw⟩ := generic_polymer_one_time_mesh γ Q hQ t
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let A : Set ℝ := Set.Icc (mu * t.1) (nu * t.1)
  have hA : MeasurableSet (e ⁻¹' A) := measurableSet_Icc.preimage e.measurable
  have hev : Measurable (fun X : BackwardPolymerPath t.1 =>
      fun i : Fin 1 => X (τ i.castSucc)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hm := congrArg (fun m : Measure (Fin 1 → ℝ) => m (e ⁻¹' A)) hlaw
  rw [Measure.map_apply hev hA, withDensity_apply _ hA] at hm
  have hpre : (fun X : BackwardPolymerPath t.1 =>
      fun i : Fin 1 => X (τ i.castSucc)) ⁻¹' (e ⁻¹' A) =
      genericVelocityInterval t mu nu := by
    have hz : τ 0 = ⟨0, t.2.le⟩ := Subtype.ext hzero
    ext X
    simp only [Set.mem_preimage, genericVelocityInterval, Set.mem_ofPred_eq, A,
      Set.mem_Icc, e, MeasurableEquiv.funUnique_apply]
    change (mu * t.1 ≤ X (τ 0) ∧ X (τ 0) ≤ nu * t.1) ↔ _
    rw [hz]
  rw [hpre] at hm
  have heq : ∀ u : Fin 1 → ℝ,
      genericPolymerMeshDensity γ t.1 0 1 τ hτ u =
        genericPolymerDensity γ 0 t.1 t.2 (e u) 0 := by
    intro u
    simp [genericPolymerMeshDensity, e, hzero, hlast]
    change genericPolymerDensity γ 0 t.1 t.2 (u 0) (Fin.snoc (α := fun _ => ℝ) u 0 (Fin.last 1)) = _
    rw [Fin.snoc_last]
  simp_rw [heq] at hm
  have htrans := (volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_preimage_emb
    e.measurableEmbedding (fun x => ENNReal.ofReal (genericPolymerDensity γ 0 t.1 t.2 x 0)) A
  exact hm.trans htrans

private theorem generic_polymer_interval_ratio
    (γ : AppendixCExtension.Gamma) (Q : GenericPolymerFamily)
    (hQ : is_generic_polymer_family γ Q) (t : AppendixC.PositiveReal) (a b : ℝ)
    (hab : a ≤ b)
    (hG : ∀ x, 0 < genericGreen γ 0 x t.1 0 t.2)
    (hc : ∀ x, genericCocycle γ t.1 0 0 0 + genericCocycle γ 0 0 0 x =
      genericCocycle γ t.1 0 0 x)
    (hi : Integrable (genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2) volume)
    (hr : Real.exp (genericCocycle γ 0 0 t.1 0) =
      ∫ x, genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 x)
    (hzero : genericCocycle γ t.1 0 0 0 + genericCocycle γ 0 0 t.1 0 = 0) :
    Integrable (fun v => genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 (t.1 * v)) volume ∧
    0 < (∫ v, genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 (t.1 * v)) ∧
    genericVelocityIntervalMass Q t a b = ENNReal.ofReal
      ((∫ v in Icc a b, genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 (t.1 * v)) /
        (∫ v, genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 (t.1 * v))) := by
  let f := genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2
  let c := Real.exp (genericCocycle γ t.1 0 0 0)
  have hcpos : 0 < c := Real.exp_pos _
  have hfpos (x : ℝ) : 0 < f x := mul_pos (hG x) (Real.exp_pos _)
  have hd (x : ℝ) : genericPolymerDensity γ 0 t.1 t.2 x 0 = c * f x := by
    change genericGreen γ 0 x t.1 0 t.2 * Real.exp (genericCocycle γ t.1 0 0 x) = _
    rw [← hc x, Real.exp_add]
    change _ = c * (genericGreen γ 0 x t.1 0 t.2 * Real.exp _)
    ring
  -- Recovery identifies the denominator, and the cocycle gives its reciprocal.
  have hden : 0 < ∫ x, f x := by rw [← hr]; exact Real.exp_pos _
  have hrecip : c * (∫ x, f x) = 1 := by
    rw [← hr, ← Real.exp_add, hzero, Real.exp_zero]
  have hscaled : Integrable (fun v => f (t.1 * v)) volume :=
    hi.comp_mul_left' t.2.ne'
  -- Change variables in both integrals and cancel the common Jacobian.
  have hscale_all : (∫ x, f x) = t.1 * ∫ v, f (t.1 * v) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr t.2), smul_eq_mul]
    field_simp [t.2.ne']
  have hscale_set : (∫ x in Icc (a * t.1) (b * t.1), f x) =
      t.1 * ∫ v in Icc a b, f (t.1 * v) := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right hab t.2.le),
      ← intervalIntegral.integral_of_le hab]
    simpa only [mul_comm t.1 a, mul_comm t.1 b] using
      (intervalIntegral.mul_integral_comp_mul_left (a := a) (b := b) (f := f) t.1).symm
  have hden_scaled : 0 < ∫ v, f (t.1 * v) :=
    pos_of_mul_pos_right (hscale_all ▸ hden) t.2.le
  refine ⟨hscaled, hden_scaled, ?_⟩
  rw [generic_polymer_interval_mass γ Q hQ, show
    (fun x => ENNReal.ofReal (genericPolymerDensity γ 0 t.1 t.2 x 0)) =
      (fun x => ENNReal.ofReal (c * f x)) from funext fun x => congrArg _ (hd x)]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul c).integrableOn
    (ae_of_all _ fun x => (mul_pos hcpos (hfpos x)).le), integral_const_mul]
  congr 1
  apply (eq_div_iff hden_scaled.ne').2
  rw [hscale_set]
  calc
    c * (t.1 * ∫ v in Icc a b, f (t.1 * v)) * (∫ v, f (t.1 * v)) =
        (c * (t.1 * ∫ v, f (t.1 * v))) * (∫ v in Icc a b, f (t.1 * v)) := by ring
    _ = _ := by rw [← hscale_all, hrecip, one_mul]

private theorem logRate_le_of_mass_le_exp
    (Q : GenericPolymerFamily) (t : AppendixC.PositiveReal) (a b R : ℝ)
    (h : genericVelocityIntervalMass Q t a b ≤ ENNReal.ofReal (Real.exp (t.1 * R))) :
    genericDeviationLogRate Q t a b ≤ (R : EReal) := by
  have hh := ENNReal.log_monotone h
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hh
  unfold genericDeviationLogRate
  calc
    _ ≤ ((t.1⁻¹ : ℝ) : EReal) * ((t.1 * R : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_left hh (EReal.coe_nonneg.mpr (inv_nonneg.mpr t.2.le))
    _ = _ := by rw [← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ t.2.ne', one_mul]

private theorem generic_polymer_interval_exponential_bound
    (γ : AppendixCExtension.Gamma) (Q : GenericPolymerFamily)
    (hQ : is_generic_polymer_family γ Q)
    (hG : ∀ (t : AppendixC.PositiveReal) x, 0 < genericGreen γ 0 x t.1 0 t.2)
    (hc : ∀ r x s y t z : ℝ, genericCocycle γ r x s y + genericCocycle γ s y t z =
      genericCocycle γ r x t z)
    (hr : ∀ (t : AppendixC.PositiveReal),
      Integrable (genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2) volume ∧
      Real.exp (genericCocycle γ 0 0 t.1 0) =
        ∫ x, genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 x)
    (lam : ℝ)
    (hweight : ∀ C η : ℝ, 0 ≤ C → 0 < η →
      ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
        ∀ v : ℝ, |v| ≤ C →
          |Real.log (genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 (t.1 * v)) -
            (-Real.log (Real.sqrt (2 * Real.pi * t.1)) - t.1 / 24 +
              t.1 * (lam ^ 2 / 2 - (|v| - lam) ^ 2 / 2))| ≤ η * t.1)
    (a b c d gap : ℝ) (hab : a < b) (hcd : c < d) (hgap : 0 < gap)
    (haway : ∀ v ∈ Icc a b, gap ≤ abs (|v| - lam))
    (hnear : ∀ v ∈ Icc c d, abs (|v| - lam) ≤ gap / 2) :
    ∃ R : ℝ, R < 0 ∧ ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      genericVelocityIntervalMass Q t a b ≤ ENNReal.ofReal (Real.exp (t.1 * R)) := by
  -- The squared distance to the two saddles gives a strict gap on the numerator.
  let C := max (max |a| |b|) (max |c| |d|)
  have hC : 0 ≤ C := (abs_nonneg a).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hvel {l u v : ℝ} (hv : v ∈ Icc l u) (hl : |l| ≤ C) (hu : |u| ≤ C) : |v| ≤ C :=
    abs_le.mpr ⟨(neg_le_of_abs_le hl).trans hv.1, hv.2.trans (le_of_abs_le hu)⟩
  let η := gap ^ 2 / 16
  have hη : 0 < η := div_pos (sq_pos_of_pos hgap) (by norm_num)
  let R := -(gap ^ 2 / 8)
  have hR : R < 0 := neg_lt_zero.mpr (div_pos (sq_pos_of_pos hgap) (by norm_num))
  let K := (b - a) / (d - c)
  have hK : 0 < K := div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have hlarge : ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      Real.log K ≤ t.1 * (gap ^ 2 / 8) := by
    have hev : ∀ᶠ t : ℝ in atTop, Real.log K / (gap ^ 2 / 8) ≤ t := eventually_ge_atTop _
    filter_upwards [(tendsto_comap : Tendsto (fun t : AppendixC.PositiveReal => t.1)
      genericDeviationTimeFilter atTop).eventually hev] with t ht
    exact (div_le_iff₀ (by positivity : 0 < gap ^ 2 / 8)).mp ht
  refine ⟨R, hR, ?_⟩
  filter_upwards [hweight C η hC hη, hlarge] with t ht hlt
  let f := fun v => genericRecoveryIntegrand γ 0 0 0 t.1 0 t.2 (t.1 * v)
  have hzero : genericCocycle γ t.1 0 t.1 0 = 0 := by
    have h := hc t.1 0 t.1 0 t.1 0
    linarith only [h]
  obtain ⟨hf, hden, hmass⟩ := generic_polymer_interval_ratio γ Q hQ t a b hab.le
    (hG t) (fun x => hc t.1 0 0 0 0 x) (hr t).1 (hr t).2
    ((hc t.1 0 0 0 t.1 0).trans hzero)
  let B := -Real.log (Real.sqrt (2 * Real.pi * t.1)) - t.1 / 24
  let U := B + t.1 * (lam ^ 2 / 2 - gap ^ 2 / 2 + η)
  let L := B + t.1 * (lam ^ 2 / 2 - (gap / 2) ^ 2 / 2 - η)
  have hpos (v : ℝ) : 0 < f v := mul_pos (hG t _) (Real.exp_pos _)
  have hupper (v : ℝ) (hv : v ∈ Icc a b) : f v ≤ Real.exp U := by
    have h := (abs_le.mp (ht v (hvel hv
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))))).2
    have hd2 : gap ^ 2 ≤ (|v| - lam) ^ 2 :=
      (sq_le_sq₀ hgap.le (abs_nonneg _)).mpr (haway v hv) |>.trans_eq (sq_abs _)
    have hmul := mul_le_mul_of_nonneg_left hd2 t.2.le
    rw [← Real.exp_log (hpos v), Real.exp_le_exp]
    dsimp only [f, U, B]
    linarith only [h, hmul]
  have hlower (v : ℝ) (hv : v ∈ Icc c d) : Real.exp L ≤ f v := by
    have h := (abs_le.mp (ht v (hvel hv
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))))).1
    have hd2 : (|v| - lam) ^ 2 ≤ (gap / 2) ^ 2 := by
      rw [← sq_abs (|v| - lam)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hnear v hv)
    have hmul := mul_le_mul_of_nonneg_left hd2 t.2.le
    apply (Real.le_log_iff_exp_le (hpos v)).mp
    dsimp only [f, L, B]
    linarith only [h, hmul]
  -- Compare with the constant upper and lower exponential bounds on the intervals.
  have hnum : (∫ v in Icc a b, f v) ≤ (b - a) * Real.exp U := by
    have h := setIntegral_mono_on hf.integrableOn
      (integrableOn_const (C := Real.exp U) (by simp)) measurableSet_Icc hupper
    simpa only [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
      smul_eq_mul] using h
  have hsaddle : (d - c) * Real.exp L ≤ ∫ v in Icc c d, f v := by
    have h := setIntegral_mono_on (integrableOn_const (C := Real.exp L) (by simp))
      hf.integrableOn measurableSet_Icc hlower
    simpa only [setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le), smul_eq_mul] using h
  have hsaddle_pos : 0 < ∫ v in Icc c d, f v :=
    (mul_pos (sub_pos.mpr hcd) (Real.exp_pos L)).trans_le hsaddle
  have hsubset : (∫ v in Icc c d, f v) ≤ ∫ v, f v :=
    setIntegral_le_integral hf (ae_of_all _ (fun v => (hpos v).le))
  rw [hmass]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hden).mpr
  have hdiff : U - L = -(gap ^ 2 / 4) * t.1 := by dsimp [U, L, η]; ring
  have hexp : K * Real.exp (U - L) ≤ Real.exp (t.1 * R) := by
    rw [← Real.exp_log hK, ← Real.exp_add, Real.exp_le_exp, hdiff]
    dsimp [R]
    linarith only [hlt]
  calc
    (∫ v in Icc a b, f v) ≤ (b - a) * Real.exp U := hnum
    _ = (K * Real.exp (U - L)) * ((d - c) * Real.exp L) := by
      rw [Real.exp_sub]
      dsimp [K]
      field_simp [sub_ne_zero.mpr hcd.ne']
    _ ≤ (K * Real.exp (U - L)) * (∫ v in Icc c d, f v) :=
      mul_le_mul_of_nonneg_left hsaddle (mul_pos hK (Real.exp_pos _)).le
    _ ≤ Real.exp (t.1 * R) * (∫ v in Icc c d, f v) :=
      mul_le_mul_of_nonneg_right hexp hsaddle_pos.le
    _ ≤ Real.exp (t.1 * R) * (∫ v, f v) :=
      mul_le_mul_of_nonneg_left hsubset (Real.exp_pos _).le

private theorem limsup_lt_zero_of_interval_exponential_bound
    (Q : GenericPolymerFamily) (a b : ℝ)
    (h : ∃ R : ℝ, R < 0 ∧ ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      genericVelocityIntervalMass Q t a b ≤ ENNReal.ofReal (Real.exp (t.1 * R))) :
    genericDeviationLimsup Q a b < 0 := by
  obtain ⟨R, hR, hmass⟩ := h
  exact (limsup_le_of_le (by isBoundedDefault)
    (hmass.mono fun t ht => logRate_le_of_mass_le_exp Q t a b R ht)).trans_lt
      (EReal.coe_neg'.mpr hR)

private theorem interval_exponential_bound_of_split_at_zero
    (Q : GenericPolymerFamily) (a b : ℝ)
    (hleft : ∃ R : ℝ, R < 0 ∧ ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      genericVelocityIntervalMass Q t a 0 ≤ ENNReal.ofReal (Real.exp (t.1 * R)))
    (hright : ∃ R : ℝ, R < 0 ∧ ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      genericVelocityIntervalMass Q t 0 b ≤ ENNReal.ofReal (Real.exp (t.1 * R))) :
    ∃ R : ℝ, R < 0 ∧ ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      genericVelocityIntervalMass Q t a b ≤ ENNReal.ofReal (Real.exp (t.1 * R)) := by
  obtain ⟨Rleft, hRleft, hleft⟩ := hleft
  obtain ⟨Rright, hRright, hright⟩ := hright
  let R := max Rleft Rright
  have hR : R < 0 := max_lt hRleft hRright
  have hlarge : ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      Real.log 2 / (-R / 2) ≤ t.1 :=
    (tendsto_comap : Tendsto (fun t : AppendixC.PositiveReal => t.1)
      genericDeviationTimeFilter atTop).eventually (eventually_ge_atTop _)
  refine ⟨R / 2, by linarith only [hR], ?_⟩
  filter_upwards [hleft, hright, hlarge] with t hl hr ht
  -- Split the interval event at zero and add the two exponential bounds.
  have hsub : genericVelocityInterval t a b ⊆
      genericVelocityInterval t a 0 ∪ genericVelocityInterval t 0 b := by
    intro X hX
    change a * t.1 ≤ X ⟨0, t.2.le⟩ ∧ X ⟨0, t.2.le⟩ ≤ b * t.1 at hX
    by_cases hx : X ⟨0, t.2.le⟩ ≤ 0
    · exact Or.inl ⟨hX.1, by simpa only [zero_mul] using hx⟩
    · exact Or.inr ⟨by simpa only [zero_mul] using le_of_not_ge hx, hX.2⟩
  have hsum : genericVelocityIntervalMass Q t a b ≤
      genericVelocityIntervalMass Q t a 0 + genericVelocityIntervalMass Q t 0 b :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hle (r : ℝ) (h : r ≤ R) :
      ENNReal.ofReal (Real.exp (t.1 * r)) ≤ ENNReal.ofReal (Real.exp (t.1 * R)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h t.2.le))
  have hslack := (div_le_iff₀ (by linarith only [hR] : 0 < -R / 2)).mp ht
  have htwo : 2 * Real.exp (t.1 * R) = Real.exp (Real.log 2 + t.1 * R) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (t.1 * R)) + ENNReal.ofReal (Real.exp (t.1 * R)) :=
      hsum.trans (add_le_add (hl.trans (hle Rleft (le_max_left _ _)))
        (hr.trans (hle Rright (le_max_right _ _))))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul, htwo]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp]
      linarith only [hslack]

set_option linter.unusedVariables false in
/-- The finite opposite-slope bound in Qb-LDP1. The conditional proof uses
stationary_extension_properties_provider from KM-PROVE-MAIN-EXTENSION and
stationary_extension_green_marginal from KM-PROVE-MAIN-GREEN-MARGINAL. -/
theorem generic_polymer_deviations_finite_opposite_of_deps
    (h_stationary_extension_properties_provider : ∀
        {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
        (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
          (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
          (∀ r x s y t z : ℝ,
            genericCocycle γ r x s y + genericCocycle γ s y t z =
              genericCocycle γ r x t z) ∧
          (∀ (s x r t y : ℝ) (hrt : r < t),
            Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
            Real.exp (genericCocycle γ s x t y) =
              ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
          ∀ t : ℝ, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1) ∧
        ∀ t : ℝ, Measure.map (fun γ => genericProfile γ t) ν =
          Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (h_stationary_extension_green_marginal : ∀
        {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
        ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
          Measurable G ∧
          (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
            G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
          Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
            Measure.map G M.probability)
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →

          (∀ lam : ℝ, 0 < lam → lamPlus = (lam : EReal) →
            lamMinus = ((-lam : ℝ) : EReal) →
              (∀ mu nu : ℝ, -lam < mu → mu < nu → nu < lam →
                genericDeviationLimsup Q mu nu < 0) ∧
              (∀ nuPrime nu muPrime mu : ℝ, lam < nu → nu < nuPrime →
                muPrime < mu → mu < -lam →
                  genericDeviationLimsup Q muPrime mu < 0 ∧
                  genericDeviationLimsup Q nu nuPrime < 0)) := by
  let := hν.1
  -- Fix the deterministic slope, if there is one in the finite opposite-slope case.
  by_cases hcase : ∃ l : ℝ, 0 < l ∧
      is_deterministic_extended_slopes P ((-l : ℝ) : EReal) (l : EReal)
  · obtain ⟨l, _, hsl⟩ := hcase
    obtain ⟨⟨E₀, hE₀, hE₀mass, hprop⟩, hprofile⟩ :=
      h_stationary_extension_properties_provider M P hP ν hν
    obtain ⟨G, hG, hGval, hGlaw⟩ := h_stationary_extension_green_marginal M P ν hν
    obtain ⟨E₁, hE₁ae, hE₁, hweight⟩ :=
      (generic_deviation_weight_ae_of_marginals M P ν G hG hGval hGlaw
        (hprofile 0) l hsl).exists_measurable_mem
    have hEae : E₀ ∩ E₁ ∈ ae ν :=
      inter_mem ((mem_ae_iff_prob_eq_one hE₀).mpr hE₀mass) hE₁ae
    refine ⟨E₀ ∩ E₁, hE₀.inter hE₁, (mem_ae_iff_prob_eq_one (hE₀.inter hE₁)).mp hEae,
      ?_⟩
    intro γ hγ Q hQ lamMinus lamPlus hslopes lam hlam hplus hminus
    subst lamPlus
    subst lamMinus
    have hsame := deterministic_finite_right_slope_unique P lam l hslopes.1 hsl.1
    subst l
    obtain ⟨hpos, hcocycle, hrecovery, _⟩ := hprop γ hγ.1
    have hbound := generic_polymer_interval_exponential_bound γ Q hQ
      (fun t x => hpos 0 t.1 t.2 x 0) hcocycle
      (fun t => hrecovery 0 0 0 t.1 0 t.2) lam (hweight γ hγ.2)
    have hright_saddle (gap : ℝ) (v : ℝ) (hv : v ∈ Icc lam (lam + gap / 2)) :
        abs (|v| - lam) ≤ gap / 2 := by
      rw [abs_of_nonneg (hlam.le.trans hv.1), abs_of_nonneg (sub_nonneg.mpr hv.1)]
      linarith only [hv.2]
    have hleft_saddle (gap : ℝ) (v : ℝ) (hv : v ∈ Icc (-lam - gap / 2) (-lam)) :
        abs (|v| - lam) ≤ gap / 2 := by
      rw [abs_of_nonpos (hv.2.trans (neg_nonpos.mpr hlam.le)),
        abs_of_nonneg (by linarith only [hv.2] : 0 ≤ -v - lam)]
      linarith only [hv.1]
    -- Compare each half of the interior to the corresponding saddle.
    constructor
    · intro a b ha hab hb
      have hright {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < lam) :=
        hbound x y lam (lam + (lam - y) / 2) (lam - y) hxy
          (by linarith only [hy]) (sub_pos.mpr hy)
          (fun v hv => by
            rw [abs_of_nonneg (hx.trans hv.1), abs_of_nonpos (sub_nonpos.mpr (hv.2.trans hy.le))]
            linarith only [hv.2])
          (hright_saddle (lam - y))
      have hleft {x y : ℝ} (hx : -lam < x) (hxy : x < y) (hy : y ≤ 0) :=
        hbound x y (-lam - (lam + x) / 2) (-lam) (lam + x) hxy
          (by linarith only [hx]) (by linarith only [hx])
          (fun v hv => by
            rw [abs_of_nonpos (hv.2.trans hy), abs_of_nonpos (by linarith only [hv.1, hx] :
              -v - lam ≤ 0)]
            linarith only [hv.1])
          (hleft_saddle (lam + x))
      apply limsup_lt_zero_of_interval_exponential_bound
      by_cases hza : 0 ≤ a
      · exact hright hza hab hb
      by_cases hbz : b ≤ 0
      · exact hleft ha hab hbz
      exact interval_exponential_bound_of_split_at_zero Q a b
        (hleft ha (lt_of_not_ge hza) le_rfl) (hright le_rfl (lt_of_not_ge hbz) hb)
    -- Compare each exterior interval to the neighborhood on its own half-line.
    · intro b a c d ha hab hcd hd
      constructor
      · let gap := -lam - d
        have hg : 0 < gap := sub_pos.mpr hd
        apply limsup_lt_zero_of_interval_exponential_bound
        apply hbound c d (-lam - gap / 2) (-lam) gap hcd (by linarith) hg
        · intro v hv
          rw [abs_of_nonpos (hv.2.trans (hd.le.trans (neg_nonpos.mpr hlam.le)))]
          apply le_trans _ (le_abs_self _)
          dsimp [gap]
          linarith only [hv.2]
        · exact hleft_saddle gap
      · let gap := a - lam
        have hg : 0 < gap := sub_pos.mpr ha
        apply limsup_lt_zero_of_interval_exponential_bound
        apply hbound a b lam (lam + gap / 2) gap hab (by linarith) hg
        · intro v hv
          rw [abs_of_nonneg (hlam.le.trans (ha.le.trans hv.1))]
          exact (sub_le_sub_right hv.1 lam).trans (le_abs_self _)
        · exact hright_saddle gap
  · refine ⟨univ, MeasurableSet.univ, measure_univ, ?_⟩
    intro _ _ _ _ lamMinus lamPlus hslopes lam hlam hplus hminus
    subst lamPlus
    subst lamMinus
    exact (hcase ⟨lam, hlam, hslopes⟩).elim

end KPZErgodicity

end
