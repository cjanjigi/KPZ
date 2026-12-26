module

public import KPZErgodicity.Main.StationaryPolymerDeviations.OneInfiniteCaseAux
public import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
public import KPZErgodicity.Main.StationaryExtension.GreenMarginal
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericDeviationLimsup
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericRecoveryIntegrand

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem interval_mass
    (γ : AppendixCExtension.Gamma) (Q : GenericPolymerFamily)
    (hQ : is_generic_polymer_family γ Q) (t : AppendixC.PositiveReal) (l u : ℝ)
    (hc : ∀ r x s y t z : ℝ, genericCocycle γ r x s y + genericCocycle γ s y t z =
      genericCocycle γ r x t z) :
    let f := fun x : ℝ => genericGreen γ 0 x t.1 0 t.2 *
      Real.exp (genericCocycle γ t.1 0 0 0 + genericCocycle γ 0 0 0 x)
    IntegrableOn f (Icc (l * t.1) (u * t.1)) ∧ genericVelocityIntervalMass Q t l u =
      ∫⁻ x in Icc (l * t.1) (u * t.1), ENNReal.ofReal (f x) := by
  let τ : Fin 2 → Iic t.1 := Fin.cons ⟨0, t.2.le⟩ (fun _ => ⟨t.1, le_rfl⟩)
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact t.2
  have hmesh := (hQ t.1 0).2 1 τ hτ rfl
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he := volume_preserving_funUnique (Fin 1) ℝ
  let A := Icc (l * t.1) (u * t.1)
  let F : BackwardPolymerPath t.1 → Fin 1 → ℝ := fun X i => X (τ i.castSucc)
  have hF : Measurable F := Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  let f := fun x : ℝ => genericGreen γ 0 x t.1 0 t.2 *
      Real.exp (genericCocycle γ t.1 0 0 0 + genericCocycle γ 0 0 0 x)
  have hg : Continuous (fun x : ℝ => genericGreen γ 0 x t.1 0 t.2) :=
    γ.1.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hb : Continuous (genericCocycle γ 0 0 0) := γ.2.continuous.comp (by fun_prop)
  have hf : Continuous f := hg.mul (Real.continuous_exp.comp (continuous_const.add hb))
  refine ⟨hf.integrableOn_Icc, ?_⟩
  -- Read the one-point time mesh, then identify its single coordinate with ℝ.
  have hA : MeasurableSet A := measurableSet_Icc
  have hmA : MeasurableSet (e ⁻¹' A) := hA.preimage e.measurable
  change (Q t.1 0).toMeasure (F ⁻¹' (e ⁻¹' A)) = _
  rw [← Measure.map_apply hF hmA, hmesh, withDensity_apply _ hmA,
    ← he.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun x => ENNReal.ofReal (f x)) A]
  -- The cocycle identity splits the root factor from the anchored profile.
  apply setLIntegral_congr_fun hmA
  intro v _
  simp only [genericPolymerMeshDensity, Fin.prod_univ_one, genericPolymerDensity,
    genericRecoveryIntegrand]
  change ENNReal.ofReal (genericGreen γ 0 (v 0) t.1 0 t.2 *
    Real.exp (genericCocycle γ t.1 0 0 (v 0))) = ENNReal.ofReal (f (v 0))
  rw [← hc t.1 0 0 0 0 (v 0)]

private theorem compact_finite_slope (b : C(ℝ, ℝ)) (s a L : ℝ) (hL : 0 < L)
    (htail : ∀ δ : ℝ, 0 < δ → ∀ᶠ w : ℝ in atTop,
      |b (-s * w) - a * (-s * w)| ≤ δ * w) :
    ∀ᶠ t : ℝ in atTop, ∀ w ∈ Icc 0 (L * t),
      b (-s * w) ≤ a * (-s * w) + t / 4 := by
  let δ := 1 / (4 * L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.1 (htail δ hδ)
  let d : ℝ → ℝ := fun w => |b (-s * w) - a * (-s * w)|
  have hd : Continuous d := by fun_prop
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image hd.continuousOn
  filter_upwards [eventually_ge_atTop (4 * K)] with t ht w hw
  -- The finite-slope tail handles large positions. Continuity handles the
  -- compact remainder, including the endpoint zero.
  have hle : d w ≤ t / 4 := by
    by_cases h : R ≤ w
    · have hscale : δ * (L * t) = t / 4 := by dsimp [δ]; field_simp
      exact (hR w h).trans ((mul_le_mul_of_nonneg_left hw.2 hδ.le).trans_eq hscale)
    · have hk : d w ≤ K := hK ⟨w, ⟨hw.1, le_of_not_ge h⟩, rfl⟩
      linarith
  have hwle := (le_abs_self (b (-s * w) - a * (-s * w))).trans hle
  linarith

private theorem heat_velocity (t x : ℝ) (ht : 0 < t) :
    GreensCDRP.heat t (-x) =
      GreensCDRP.heat t 0 * Real.exp (-(x ^ 2) / (2 * t)) := by
  rw [GreensCDRP.HeatKernel.heat_eq_of_pos ht, GreensCDRP.HeatKernel.heat_eq_of_pos ht]
  simp

private theorem limsup_of_interval_bound (Q : GenericPolymerFamily) (l u L : ℝ)
    (hL : 0 < L)
    (h : ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      genericVelocityIntervalMass Q t l u ≤ ENNReal.ofReal (L * Real.exp (-t.1))) :
    genericDeviationLimsup Q l u < 0 := by
  have htime : ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      2 * Real.log L ≤ t.1 := by
    exact (tendsto_comap : Tendsto Subtype.val genericDeviationTimeFilter atTop).eventually
      (eventually_ge_atTop _)
  have hr : ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter,
      genericDeviationLogRate Q t l u ≤ ((-1 / 2 : ℝ) : EReal) := by
    filter_upwards [h, htime] with t hb ht
    unfold genericDeviationLogRate
    have hlog := ENNReal.log_monotone hb
    rw [ENNReal.log_ofReal_of_pos (mul_pos hL (Real.exp_pos _)),
      Real.log_mul hL.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    calc
      _ ≤ ((t.1⁻¹ : ℝ) : EReal) * ((Real.log L + -t.1 : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_nonneg.mpr t.2.le))
      _ ≤ _ := by
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
        rw [inv_mul_eq_div, div_le_iff₀ t.2]
        linarith
  exact (limsup_le_of_le (h := hr)).trans_lt (by norm_num)

private theorem deviation_of_oriented_slopes
    (γ : AppendixCExtension.Gamma) (Q : GenericPolymerFamily)
    (hQ : is_generic_polymer_family γ Q)
    (hc : ∀ r x s y t z : ℝ, genericCocycle γ r x s y + genericCocycle γ s y t z =
      genericCocycle γ r x t z)
    (hshape : ∀ C : ℕ, ∃ N : ℕ, ∀ (t : ℝ) (ht : 0 < t), (N : ℝ) ≤ t →
      ∀ x : ℝ, |x| ≤ C * t →
        GreensCDRP.heat t (-x) * Real.exp (-t / 24 - t / 4) ≤
            genericGreen γ 0 x t 0 ht ∧
        genericGreen γ 0 x t 0 ht ≤ GreensCDRP.heat t (-x) * Real.exp (-t / 24 + t / 4))
    (s a L : ℝ) (hs : s = 1 ∨ s = -1) (hL : 0 < L)
    (hfin : ∀ δ : ℝ, 0 < δ → ∀ᶠ w : ℝ in atTop,
      |genericCocycle γ 0 0 0 (-s * w) - a * (-s * w)| ≤ δ * w)
    (hinf : ∀ g : ℝ, ∀ᶠ w : ℝ in atTop,
      g * w ≤ genericCocycle γ 0 0 0 (s * w)) :
    genericDeviationLimsup Q (min (-s * L) 0) (max (-s * L) 0) < 0 := by
  let b : C(ℝ, ℝ) := ⟨genericCocycle γ 0 0 0, γ.2.continuous.comp (by fun_prop)⟩
  have hcompact := compact_finite_slope b s a L hL hfin
  -- Choose the separated denominator interval `[g,g+1]` in oriented velocity.
  let g : ℝ := |a| + 4
  have hg : 1 ≤ g := by dsimp [g]; linarith [abs_nonneg a]
  have hgap : 6 < g ^ 2 - a ^ 2 := by dsimp [g]; nlinarith [sq_abs a, abs_nonneg a]
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hinf g)
  obtain ⟨C, hC⟩ := exists_nat_ge (max L (g + 1))
  obtain ⟨N, hN⟩ := hshape C
  have hL' : L ≤ (C : ℝ) := (le_max_left _ _).trans hC
  have hg' : g + 1 ≤ (C : ℝ) := (le_max_right _ _).trans hC
  let l := min (-s * L) 0
  let u := max (-s * L) 0
  let p := min (s * g) (s * (g + 1))
  let q := max (s * g) (s * (g + 1))
  have hlen : u - l = L := by
    rcases hs with rfl | rfl
    · simp [l, u, min_eq_left (neg_nonpos.mpr hL.le), max_eq_right (neg_nonpos.mpr hL.le)]
    · simp [l, u, min_eq_right hL.le, max_eq_left hL.le]
  have hlen' : q - p = 1 := by
    rcases hs with rfl | rfl <;> simp [p, q]
  refine limsup_of_interval_bound Q l u L hL ?_
  have htc : Tendsto Subtype.val genericDeviationTimeFilter (atTop : Filter ℝ) := tendsto_comap
  filter_upwards [htc.eventually hcompact, htc.eventually (eventually_ge_atTop (max (N : ℝ) R))]
    with t ht hlarge
  have htN : (N : ℝ) ≤ t.1 := (le_max_left _ _).trans hlarge
  have htR : R ≤ t.1 := (le_max_right _ _).trans hlarge
  let A := Icc (l * t.1) (u * t.1)
  let B := Icc (p * t.1) (q * t.1)
  have hgeomA (x : ℝ) (hx : x ∈ A) : |x| ≤ L * t.1 ∧ -s * |x| = x := by
    rcases hs with rfl | rfl
    · have hx' : x ∈ Icc (-L * t.1) 0 := by
        simpa [A, l, u, min_eq_left (neg_nonpos.mpr hL.le),
          max_eq_right (neg_nonpos.mpr hL.le)] using hx
      rw [abs_of_nonpos hx'.2]
      simp only [neg_mul, one_mul, neg_neg, and_true]
      linarith [hx'.1]
    · have hx' : x ∈ Icc 0 (L * t.1) := by
        simpa [A, l, u, min_eq_right hL.le, max_eq_left hL.le] using hx
      simp [abs_of_nonneg hx'.1, hx'.2]
  have hgeomB (x : ℝ) (hx : x ∈ B) :
      g * t.1 ≤ |x| ∧ |x| ≤ (g + 1) * t.1 ∧ s * |x| = x := by
    have hgg : g ≤ g + 1 := by linarith
    rcases hs with rfl | rfl
    · have hx' : x ∈ Icc (g * t.1) ((g + 1) * t.1) := by
        simpa [B, p, q, min_eq_left hgg, max_eq_right hgg] using hx
      have hx0 : 0 ≤ x := (mul_nonneg (by linarith) t.2.le).trans hx'.1
      simpa [abs_of_nonneg hx0] using hx'
    · have hx' : x ∈ Icc (-(g + 1) * t.1) (-g * t.1) := by
        have hh := neg_le_neg hgg
        simpa [B, p, q, min_eq_right hh, max_eq_left hh] using hx
      have hx0 : x ≤ 0 := hx'.2.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) t.2.le)
      simp only [abs_of_nonpos hx0, neg_mul, one_mul, neg_neg, and_true]
      constructor <;> linarith [hx'.1, hx'.2]
  let k := GreensCDRP.heat t.1 0 * Real.exp (genericCocycle γ t.1 0 0 0 - t.1 / 24)
  have hk : 0 ≤ k := mul_nonneg (GreensCDRP.HeatKernel.heat_pos t.2 0).le (Real.exp_pos _).le
  let U := (a ^ 2 / 2 + 1 / 2) * t.1
  let V := (g ^ 2 / 2 - 1 / 2 - 1 / 4) * t.1
  let f := fun x : ℝ => genericGreen γ 0 x t.1 0 t.2 *
      Real.exp (genericCocycle γ t.1 0 0 0 + genericCocycle γ 0 0 0 x)
  -- Combine the Green shape and the finite-side envelope, then complete the square.
  have hupper (x : ℝ) (hx : x ∈ A) : f x ≤ k * Real.exp U := by
    obtain ⟨hxL, hsx⟩ := hgeomA x hx
    have hbx := ht |x| ⟨abs_nonneg x, hxL⟩
    change b (-s * |x|) ≤ a * (-s * |x|) + t.1 / 4 at hbx
    rw [hsx] at hbx
    change genericCocycle γ 0 0 0 x ≤ _ at hbx
    have hgreen := (hN t.1 t.2 htN x (hxL.trans
      (mul_le_mul_of_nonneg_right hL' t.2.le))).2
    have hpar : -(x ^ 2) / (2 * t.1) + a*x ≤ a ^ 2 / 2 * t.1 := by
      have hp : 0 < 2 * t.1 := mul_pos (by norm_num) t.2
      apply (mul_le_mul_iff_left₀ hp).mp
      rw [add_mul, div_mul_cancel₀ _ hp.ne']
      nlinarith only [sq_nonneg (x - a * t.1)]
    refine (mul_le_mul_of_nonneg_right hgreen (Real.exp_pos _).le).trans ?_
    rw [heat_velocity _ _ t.2]
    simp only [mul_assoc, ← Real.exp_add, k]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [U]; linarith))
      (GreensCDRP.HeatKernel.heat_pos t.2 0).le
  -- On the separated interval, the infinite slope dominates the chosen linear profile.
  have hlower (x : ℝ) (hx : x ∈ B) : k * Real.exp V ≤ f x := by
    obtain ⟨hxg, hxu, hsx⟩ := hgeomB x hx
    have hxR : R ≤ |x| := htR.trans ((le_mul_of_one_le_left t.2.le hg).trans hxg)
    have hb := hR |x| hxR
    rw [hsx] at hb
    have hgreen := (hN t.1 t.2 htN x (hxu.trans
      (mul_le_mul_of_nonneg_right hg' t.2.le))).1
    have hsq : (|x| - g * t.1) ^ 2 ≤ t.1 ^ 2 := by
      apply sq_le_sq₀ (by linarith : 0 ≤ |x| - g * t.1) t.2.le |>.2
      linarith
    have hpar : (g ^ 2 / 2 - 1 / 2) * t.1 ≤ -(x ^ 2) / (2 * t.1) + g * |x| := by
      have hp : 0 < 2 * t.1 := mul_pos (by norm_num) t.2
      apply (mul_le_mul_iff_left₀ hp).mp
      rw [add_mul, div_mul_cancel₀ _ hp.ne']
      nlinarith only [sq_abs x, hsq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hgreen (Real.exp_pos _).le)
    rw [heat_velocity _ _ t.2]
    simp only [mul_assoc, ← Real.exp_add, k]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [V]; linarith))
      (GreensCDRP.HeatKernel.heat_pos t.2 0).le
  -- Compare the numerator with the separated part of the normalizing mass.
  have hAvol : volume A = ENNReal.ofReal (L * t.1) := by
    rw [Real.volume_Icc, ← sub_mul, hlen]
  have hBvol : volume B = ENNReal.ofReal t.1 := by
    rw [Real.volume_Icc, ← sub_mul, hlen', one_mul]
  have hnum : genericVelocityIntervalMass Q t l u ≤
      ENNReal.ofReal (L * t.1) * ENNReal.ofReal (k * Real.exp U) := by
    rw [(interval_mass γ Q hQ t l u hc).2, ← hAvol, mul_comm (volume A), ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc (fun x hx => ENNReal.ofReal_le_ofReal (hupper x hx))
  have hden : ENNReal.ofReal t.1 * ENNReal.ofReal (k * Real.exp V) ≤ 1 := by
    rw [← hBvol, mul_comm (volume B), ← setLIntegral_const]
    refine (setLIntegral_mono' measurableSet_Icc
      (fun x hx => ENNReal.ofReal_le_ofReal (hlower x hx))).trans ?_
    rw [← (interval_mass γ Q hQ t p q hc).2]
    exact prob_le_one
  have huv : U ≤ -t.1 + V := by
    dsimp [U, V]
    nlinarith [mul_pos (sub_pos.mpr hgap) t.2]
  have hratio : ENNReal.ofReal (k * Real.exp U) ≤
      ENNReal.ofReal (Real.exp (-t.1)) * ENNReal.ofReal (k * Real.exp V) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv) hk
  refine hnum.trans ((mul_le_mul_right hratio _).trans ?_)
  rw [ENNReal.ofReal_mul hL.le, ENNReal.ofReal_mul hL.le]
  calc
    _ = (ENNReal.ofReal L * ENNReal.ofReal (Real.exp (-t.1))) *
        (ENNReal.ofReal t.1 * ENNReal.ofReal (k * Real.exp V)) := by ac_rfl
    _ ≤ _ := (mul_le_mul_right hden _).trans_eq (mul_one _)

private theorem eventually_right_coordinate {p : SpatialSlopePoint → Prop}
    (h : ∀ᶠ x in Filter.comap Subtype.val atTop, p x) :
    ∀ᶠ w : ℝ in atTop, ∀ hw : 0 < w, p ⟨w, hw.ne'⟩ := by
  obtain ⟨R, _, hR⟩ := ((atTop_basis (α := ℝ)).comap Subtype.val).eventually_iff.1 h
  filter_upwards [eventually_ge_atTop R] with w hw hw0
  exact hR (x := ⟨w, hw0.ne'⟩) hw

private theorem eventually_left_coordinate {p : SpatialSlopePoint → Prop}
    (h : ∀ᶠ x in Filter.comap Subtype.val atBot, p x) :
    ∀ᶠ w : ℝ in atTop, ∀ hw : 0 < w, p ⟨-w, neg_ne_zero.mpr hw.ne'⟩ := by
  obtain ⟨R, _, hR⟩ := ((atBot_basis (α := ℝ)).comap Subtype.val).eventually_iff.1 h
  filter_upwards [eventually_ge_atTop (-R)] with w hw hw0
  exact hR (x := ⟨-w, neg_ne_zero.mpr hw0.ne'⟩) (by
    change -w ≤ R
    linarith)

private theorem finite_slope_error {b : ℝ → ℝ} {a δ : ℝ} (x : SpatialSlopePoint)
    (h : dist (b x.1 / x.1) a < δ) :
    |b x.1 - a * x.1| ≤ δ * |x.1| := by
  rw [Real.dist_eq, div_sub' x.2, mul_comm x.1 a, abs_div] at h
  exact ((div_lt_iff₀ (abs_pos.mpr x.2)).mp h).le

private theorem right_slope_neBot :
    (Filter.comap (Subtype.val : SpatialSlopePoint → ℝ) atTop).NeBot :=
  Filter.comap_neBot fun A hA => by
    obtain ⟨R, hR⟩ := mem_atTop_sets.mp hA
    have hp : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
    exact ⟨⟨max 1 R, hp.ne'⟩, hR _ (le_max_right _ _)⟩

private theorem left_slope_neBot :
    (Filter.comap (Subtype.val : SpatialSlopePoint → ℝ) atBot).NeBot :=
  Filter.comap_neBot fun A hA => by
    obtain ⟨R, hR⟩ := mem_atBot_sets.mp hA
    have hn : min (-1) R < 0 := (min_le_left _ _).trans_lt (by norm_num)
    exact ⟨⟨min (-1) R, hn.ne⟩, hR _ (min_le_right _ _)⟩

universe u

/-- The finite-side deviations of `Qb-LDP2`. The parallel proof uses
`stationary_extension_properties_provider` from `KM-PROVE-MAIN-EXTENSION`
and `stationary_extension_green_marginal` from `KM-PROVE-MAIN-GREEN-MARGINAL`. -/
theorem generic_polymer_deviations_finite_side_of_deps
    (h_stationary_extension_properties_provider :
        ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (_hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (_hν : AppendixCExtension.IsExtension M P ν),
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
    (h_stationary_extension_green_marginal :
        ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (ν : Measure AppendixCExtension.Gamma) (_hν : AppendixCExtension.IsExtension M P ν),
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

          ((lamPlus = ⊤ → ∀ a : ℝ, lamMinus = (a : EReal) →
              ∀ mu : ℝ, mu < 0 → genericDeviationLimsup Q mu 0 < 0) ∧
            (lamMinus = ⊥ → ∀ a : ℝ, lamPlus = (a : EReal) →
              ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu < 0)) := by
  classical
  let := hν.1
  obtain ⟨⟨E₀, hE₀, hE₀mass, hprops⟩, hprofile⟩ :=
    h_stationary_extension_properties_provider M P hP ν hν
  obtain ⟨G, hG, hphys, hlaw⟩ := h_stationary_extension_green_marginal M P ν hν
  have hgreen := one_infinite_green_bounds M ν G hG hphys hlaw
  -- Fix a deterministic slope pair if one exists. Its uniqueness makes the
  -- resulting event valid for every pair in the conclusion.
  by_cases hex : ∃ a b, is_deterministic_extended_slopes P a b
  · obtain ⟨a₀, b₀, h₀⟩ := hex
    have hslopes a b := one_infinite_slope_limits P ν (hprofile 0) a b
    have hfixed := hslopes a₀ b₀ h₀
    have huniq (a b : EReal) (hab : is_deterministic_extended_slopes P a b) :
        a = a₀ ∧ b = b₀ := by
      let := left_slope_neBot
      let := right_slope_neBot
      obtain ⟨γ, ⟨h₁, h₂⟩, h₃, h₄⟩ := ((hslopes a b hab).and hfixed).exists
      exact ⟨tendsto_nhds_unique h₁ h₃, tendsto_nhds_unique h₂ h₄⟩
    have hbase : ∀ᵐ γ ∂ν, γ ∈ E₀ := (ae_mem_iff_measure_eq hE₀.nullMeasurableSet).2
      (hE₀mass.trans (measure_univ : ν univ = 1).symm)
    have hgood := hbase.and (hgreen.and hfixed)
    obtain ⟨D, hD, hDm, hD0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
    refine ⟨Dᶜ, hDm.compl, ?_, ?_⟩
    · rw [measure_compl hDm (measure_ne_top ν D), hD0, measure_univ, tsub_zero]
    intro γ hγ Q hQ lamMinus lamPlus hlam
    have hγ' := not_not.mp (fun hn => hγ (hD hn))
    obtain ⟨hmem, hshape, hleft, hright⟩ := hγ'
    obtain ⟨rfl, rfl⟩ := huniq lamMinus lamPlus hlam
    have hc := (hprops γ hmem).2.1
    constructor
    · intro htop a ha mu hmu
      rw [htop] at hright
      rw [ha] at hleft
      have hf δ (hδ : 0 < δ) := eventually_left_coordinate
        (Metric.tendsto_nhds.1 (EReal.tendsto_coe.1 hleft) δ hδ)
      have hi g := eventually_right_coordinate
        (eventually_ge_atTop g |> (EReal.tendsto_coe_nhds_top_iff.1 hright).eventually)
      have hdev := deviation_of_oriented_slopes γ Q hQ hc hshape 1 a (-mu) (Or.inl rfl)
        (neg_pos.mpr hmu)
        (fun δ hδ => by
          filter_upwards [hf δ hδ, eventually_gt_atTop (0 : ℝ)] with w hw hw0
          have hh := finite_slope_error ⟨-w, neg_ne_zero.mpr hw0.ne'⟩ (hw hw0)
          simpa [abs_of_pos hw0] using hh)
        (fun g => by
          filter_upwards [hi g, eventually_gt_atTop (0 : ℝ)] with w hw hw0
          simpa only [one_mul] using (le_div_iff₀ hw0).mp (hw hw0))
      simpa only [neg_mul, one_mul, neg_neg, min_eq_left hmu.le, max_eq_right hmu.le] using hdev
    · intro hbot a ha u hu
      rw [hbot] at hleft
      rw [ha] at hright
      have hf δ (hδ : 0 < δ) := eventually_right_coordinate
        (Metric.tendsto_nhds.1 (EReal.tendsto_coe.1 hright) δ hδ)
      have hi g := eventually_left_coordinate
        ((EReal.tendsto_coe_nhds_bot_iff.1 hleft).eventually (eventually_le_atBot (-g)))
      have hdev := deviation_of_oriented_slopes γ Q hQ hc hshape (-1) a u (Or.inr rfl) hu
        (fun δ hδ => by
          filter_upwards [hf δ hδ, eventually_gt_atTop (0 : ℝ)] with w hw hw0
          have hh := finite_slope_error ⟨w, hw0.ne'⟩ (hw hw0)
          simpa [abs_of_pos hw0] using hh)
        (fun g => by
          filter_upwards [hi g, eventually_gt_atTop (0 : ℝ)] with w hw hw0
          have hh := (div_le_iff_of_neg (neg_neg_of_pos hw0)).mp (hw hw0)
          simpa only [neg_mul, one_mul, mul_neg, neg_neg] using hh)
      simpa only [neg_neg, one_mul, min_eq_right hu.le, max_eq_left hu.le] using hdev
  · exact ⟨univ, MeasurableSet.univ, measure_univ,
      fun _ _ _ _ a b hab => (hex ⟨a, b, hab⟩).elim⟩

end KPZErgodicity

end
