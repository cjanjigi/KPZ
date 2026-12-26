module

public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Main.Shape.LineRatioComparison
public import KPZErgodicity.Main.Shape.LineCentralMass
public import KPZErgodicity.Main.Shape.LineExteriorMass
public import KPZErgodicity.Main.Shape.CesaroPointConeTransfer
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.RatioEndpointBox
public import KPZErgodicity.Main.Shape.ExtendedPointRatioFromCone
import Mathlib.Tactic

@[expose] public section

open MeasureTheory

namespace KPZErgodicity

/-- The central and exterior integrability in `line_central_mass` and
`line_exterior_mass`, together with a positive central mass, give the literal
positive finite integral required by `is_line_source_ratio` in `pr:buslim`. -/
theorem line_positive_finite_integral_of_central
    (F : ℝ → ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hcentral : IntegrableOn F s volume) (hexterior : IntegrableOn F sᶜ volume)
    (hF : ∀ x, 0 ≤ F x) (hpositive : 0 < ∫ x in s, F x) :
    AppendixC.positive_finite_integral F Set.univ := by
  -- Combine the two integrable pieces into the full integral.
  have hfull : Integrable F volume := by
    have h := integrableOn_union.mpr ⟨hcentral, hexterior⟩
    simpa only [Set.union_compl_self, integrableOn_univ] using h
  refine ⟨hfull.integrableOn, ?_⟩
  -- The exterior contribution is nonnegative, so the full mass is positive.
  have hnonneg : 0 ≤ ∫ x in sᶜ, F x :=
    integral_nonneg_of_ae (ae_restrict_of_ae (ae_of_all _ hF))
  have hsplit := integral_add_compl hs hfull
  simp only [Measure.restrict_univ]
  linarith


open Filter Set AppendixC
open scoped Topology

/-- The central and exterior estimates `line_central_mass` and
`line_exterior_mass` imply a uniform relative exterior bound at any two
bounded terminal endpoints, as required by `pr:buslim` (KM-E12). -/
theorem line_exterior_le_central_uniform (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (nhds 0))
    (f : InitialDatum) (lam : ℝ) (hf : f ∈ initialDataClass lam)
    (C δ ε : ℝ) (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧
      ∀ᶠ r : NegativeReal in negativeInfinity,
        ∀ s x t y : ℝ, |s| ≤ C → |x| ≤ C → |t| ≤ C → |y| ≤ C →
          ∀ (hrs : (r : ℝ) < s) (hrt : (r : ℝ) < t),
            let S := Icc ((lam - d) * |(r : ℝ)|) ((lam + d) * |(r : ℝ)|)
            let F := fun u => green g.1 r u t y hrt * (f ⟨r, r.property.le⟩ u : ℝ)
            let G := fun u => green g.1 r u s x hrs * (f ⟨r, r.property.le⟩ u : ℝ)
            IntegrableOn F Sᶜ volume ∧ IntegrableOn G S volume ∧
              0 < (∫ u in S, G u) ∧
              (∫ u in Sᶜ, F u) ≤ ε * (∫ u in S, G u) := by
  -- Choose the exterior width before selecting a smaller central rate tolerance.
  obtain ⟨d, γ, hd, hdδ, hγ, hext⟩ := line_exterior_mass g hshape f lam hf C δ hC hδ
  have hcentral := line_central_mass g hshape f lam hf d C (γ / 2) hd hC (by positivity)
  let A := ((|lam| + 2) * C - Real.log ε) / (γ / 2)
  have hlarge : ∀ᶠ r : NegativeReal in negativeInfinity, A ≤ |(r : ℝ)| := by
    have h := (show Tendsto (fun r : NegativeReal => (r : ℝ)) negativeInfinity atBot
      from tendsto_comap).eventually (eventually_le_atBot (-A))
    filter_upwards [h] with r hr
    rw [abs_of_neg r.property]
    linarith
  refine ⟨d, hd, hdδ, ?_⟩
  filter_upwards [hext, hcentral, hlarge] with r he hc ha s x t y hs hx ht hy hrs hrt
  obtain ⟨hFi, hF⟩ := he t y ht hrt
  obtain ⟨hGi, hG⟩ := hc s x hs hx hrs
  refine ⟨hFi, hGi, (Real.exp_pos _).trans_le hG, ?_⟩
  -- The strict negative gap absorbs the terminal-coordinate cost and log tolerance.
  have hbudget : (|lam| + 2) * C - Real.log ε ≤ (γ / 2) * |(r : ℝ)| := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < γ / 2)).mp ha
  have hy' : (|lam| + 2) * |y| ≤ (|lam| + 2) * C :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  have hexp : Real.exp ((lam ^ 2 / 2 - 1 / 24 - γ) * |(r : ℝ)| + (|lam| + 2) * |y|) ≤
      ε * Real.exp ((lam ^ 2 / 2 - 1 / 24 - γ / 2) * |(r : ℝ)|) := by
    rw [← Real.exp_log hε, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hbudget, hy']
  exact hF.trans (hexp.trans (mul_le_mul_of_nonneg_left hG hε.le))


/-- The two endpoint instances of `line_exterior_le_central_uniform` give the
literal line quotient and the two complement controls used by
`integral_ratio_bounds_of_complement` and `abs_integral_ratio_sub_le_of_complement`
in `pr:buslim` (KM-E12). -/
theorem line_ratio_with_uniform_complement (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (nhds 0))
    (f : InitialDatum) (lam : ℝ) (hf : f ∈ initialDataClass lam)
    (C δ ε : ℝ) (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧
      ∀ᶠ r : NegativeReal in negativeInfinity,
        ∀ s x t y : ℝ, |s| ≤ C → |x| ≤ C → |t| ≤ C → |y| ≤ C →
          ∀ (hrs : (r : ℝ) < s) (hrt : (r : ℝ) < t),
            let S := Icc ((lam - d) * |(r : ℝ)|) ((lam + d) * |(r : ℝ)|)
            let F := fun u => green g.1 r u t y hrt * (f ⟨r, r.property.le⟩ u : ℝ)
            let G := fun u => green g.1 r u s x hrs * (f ⟨r, r.property.le⟩ u : ℝ)
            ∃ ratio : ℝ,
              is_line_source_ratio g.1 f ⟨r, r.property.le⟩ s x t y ratio ∧
              (∫ u in Sᶜ, F u) ≤ ε * (∫ u, G u) ∧
              (∫ u in Sᶜ, G u) ≤ ε * (∫ u, G u) := by
  -- One eventual event covers both endpoint orders, with the same source interval.
  obtain ⟨d, hd, hdδ, he⟩ := line_exterior_le_central_uniform g hshape f lam hf C δ ε hC hδ hε
  refine ⟨d, hd, hdδ, ?_⟩
  filter_upwards [he] with r he rS x t y hs hx ht hy hrs hrt
  let S := Icc ((lam - d) * |(r : ℝ)|) ((lam + d) * |(r : ℝ)|)
  let F := fun u => green g.1 r u t y hrt * (f ⟨r, r.property.le⟩ u : ℝ)
  let G := fun u => green g.1 r u rS x hrs * (f ⟨r, r.property.le⟩ u : ℝ)
  obtain ⟨hFe, hGc, hGp, hFeG⟩ := he rS x t y hs hx ht hy hrs hrt
  obtain ⟨hGe, hFc, hFp, _⟩ := he t y rS x ht hy hs hx hrt hrs
  obtain ⟨_, _, _, hGeG⟩ := he rS x rS x hs hx hs hx hrs hrs
  have hFnon : ∀ u, 0 ≤ F u := by
    intro u
    exact mul_nonneg (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _)
      (g.2 ⟨(r,u,t,y), hrt.le⟩)).le (f ⟨r, r.property.le⟩ u).property.le
  have hGnon : ∀ u, 0 ≤ G u := by
    intro u
    exact mul_nonneg (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrs) _)
      (g.2 ⟨(r,u,rS,x), hrs.le⟩)).le (f ⟨r, r.property.le⟩ u).property.le
  -- The two pieces give positive finite integrals for both endpoints.
  have hFfull := line_positive_finite_integral_of_central F S measurableSet_Icc hFc hFe hFnon hFp
  have hGfull := line_positive_finite_integral_of_central G S measurableSet_Icc hGc hGe hGnon hGp
  have hGi : Integrable G volume := by simpa only [integrableOn_univ] using hGfull.1
  have hsplit := integral_add_compl (show MeasurableSet S from measurableSet_Icc) hGi
  have hGe_non : 0 ≤ ∫ u in Sᶜ, G u :=
    integral_nonneg_of_ae (ae_restrict_of_ae (ae_of_all _ hGnon))
  have hcentral_le : (∫ u in S, G u) ≤ ∫ u, G u := by linarith
  have htail : ε * (∫ u in S, G u) ≤ ε * (∫ u, G u) :=
    mul_le_mul_of_nonneg_left hcentral_le hε.le
  -- Use the literal quotient as witness; both tail errors use its denominator.
  refine ⟨(∫ u, F u) / (∫ u, G u), ?_, hFeG.trans htail, hGeG.trans htail⟩
  exact ⟨hrs, hrt, hFfull, hGfull, by simp only [Measure.restrict_univ]; rfl⟩

private theorem line_ratio_remote_threshold {P : NegativeReal → Prop}
    (hP : ∀ᶠ r in negativeInfinity, P r) (R C : ℝ) (hC : 0 < C) :
    ∃ R' : ℝ, R' < 0 ∧ R' ≤ R ∧ R' < -C ∧ ∀ r : NegativeReal, r.1 ≤ R' → P r := by
  -- Convert the exterior estimate to a cutoff and put it before both terminal times.
  change {r | P r} ∈ Filter.comap (fun r : NegativeReal => r.1) atBot at hP
  obtain ⟨A, hA, hpre⟩ := Filter.mem_comap.mp hP
  have hA' : ∀ᶠ a : ℝ in atBot, a ∈ A := hA
  obtain ⟨R₀, hR₀⟩ := eventually_atBot.mp hA'
  let R' := min R₀ (min R (-C - 1))
  have hbefore : R' < -C :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  exact ⟨R', by linarith, (min_le_right _ _).trans (min_le_left _ _), hbefore,
    fun r hr => hpre (hR₀ _ (hr.trans (min_le_left _ _)))⟩

private theorem line_source_window_subset_cone {r : NegativeReal} {lam d delta u : ℝ}
    (hd : d < delta) (hu : u ∈ Icc ((lam - d) * |r.1|) ((lam + d) * |r.1|)) :
    |u / r.1 + lam| < delta := by
  -- Divide the interval bounds by the magnitude of the negative source time.
  have hr : 0 < |r.1| := abs_pos.mpr r.2.ne
  have hl := (le_div_iff₀ hr).mpr hu.1
  have hh := (div_le_iff₀ hr).mpr hu.2
  have hneg : r.1 = -|r.1| := by rw [abs_of_neg r.2, neg_neg]
  rw [hneg, div_neg]
  apply lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) hd <;> linarith

private theorem line_green_mul_datum_nonneg (g : PositiveGreenFunction) (f : InitialDatum)
    (r : NonpositiveTime) (u t y : ℝ) (hrt : r.1 < t) :
    0 ≤ green g.1 r.1 u t y hrt * (f r u : ℝ) := by
  -- Both kernel factors are positive, and the initial datum is nonnegative.
  exact mul_nonneg (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _)
    (g.2 ⟨(r.1,u,t,y), hrt.le⟩)).le (f r u).property.le

/-- The signed point bounds from `extended_point_cone_bounds_provider` give the
line bounds of `pr:buslim(b)` using the positive compact recovery minimum and
the bounded-terminal exterior estimate of KM-E12. -/
theorem line_flank_bounds_of_point_cone (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (nhds 0))
    (f : InitialDatum) (lam : ℝ) (hf : f ∈ initialDataClass lam)
    (C eps tau : ℝ) (hC : 0 < C) (heps : 0 < eps) (htau : 0 < tau)
    (bp bm : ContinuousCocycle) (rp lp rm lm : C(RecoveryEndpoint, ℝ))
    (hp : ∀ q, is_right_recovery_integral g.1 bp ⊤ q (rp q) ∧
      is_left_recovery_integral g.1 bp ⊤ q (lp q))
    (hm : ∀ q, is_right_recovery_integral g.1 bm ⊤ q (rm q) ∧
      is_left_recovery_integral g.1 bm ⊤ q (lm q))
    (R delta : ℝ) (hR : R < 0) (hdelta : 0 < delta)
    (hpoint : ∀ r : ℝ, r ≤ R → ∀ u : ℝ, |u / r + lam| < delta →
      ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
        is_point_source_ratio g.1 r u q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
        is_flank_recovery_sum g.1 bp bm q upper ∧ is_flank_recovery_sum g.1 bm bp q lower ∧
        ratio ≤ (1 + eps) ^ 2 * upper ∧ (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio) :
    ∃ R' : ℝ, R' < 0 ∧ ∀ r : NonpositiveTime, r.1 ≤ R' →
      ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
        is_line_source_ratio g.1 f r q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
        is_flank_recovery_sum g.1 bp bm q upper ∧ is_flank_recovery_sum g.1 bm bp q lower ∧
        ratio ≤ (1 + eps) ^ 3 * upper ∧ (1 + eps) ^ (-4 : ℤ) * lower ≤ ratio := by
  -- Both literal half-masses are positive. On the compact box the upper sum attains a minimum.
  have hposp q := recovery_flanks_positive g.1 g.2 bp q _ _ (hp q).1 (hp q).2
  have hposm q := recovery_flanks_positive g.1 g.2 bm q _ _ (hm q).1 (hm q).2
  by_cases hK : (recoveryEndpointCompact C tau).Nonempty
  swap
  · exact ⟨R, hR, fun _ _ q hq => (hK ⟨q, hq⟩).elim⟩
  obtain ⟨q₀, _, hmin⟩ := (isCompact_recoveryEndpointCompact C tau htau).exists_isMinOn
    hK (rp.continuous.add lm.continuous).continuousOn
  let m := rp q₀ + lm q₀
  have hmpos : 0 < m := add_pos (hposp q₀).1 (hposm q₀).2
  let e := min (eps * (1 + eps) ^ 2 * m) (eps / (1 + eps))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  -- Use half the point width so even the boundary of the source interval stays in the cone.
  obtain ⟨d, _, hd, hremote⟩ :=
    line_ratio_with_uniform_complement g hshape f lam hf C (delta / 2) e hC (by positivity) he
  obtain ⟨R', hR', hR'R, hR'C, htail⟩ := line_ratio_remote_threshold hremote R C hC
  refine ⟨R', hR', ?_⟩
  intro r hr q hq
  rcases hq with ⟨hs, hx, ht, hy, hgap⟩
  let r' : NegativeReal := ⟨r.1, hr.trans_lt hR'⟩
  have hrs : r.1 < q.1.1 := hr.trans_lt (hR'C.trans_le (abs_le.mp hs).1)
  have hrt : r.1 < q.1.2.2.1 := hr.trans_lt (hR'C.trans_le (abs_le.mp ht).1)
  obtain ⟨ratio, hratio, htailN, htailD⟩ :=
    htail r' hr _ _ _ _ hs hx ht hy hrs hrt
  let S := Icc ((lam - d) * |r.1|) ((lam + d) * |r.1|)
  let N := fun u => green g.1 r.1 u q.1.2.2.1 q.1.2.2.2 hrt * (f r u : ℝ)
  let D := fun u => green g.1 r.1 u q.1.1 q.1.2.1 hrs * (f r u : ℝ)
  let U := rp q + lm q
  let L := rm q + lp q
  let upper := (1 + eps) ^ 2 * U
  let lower := (1 + eps) ^ (-3 : ℤ) * L
  have hU : 0 < U := add_pos (hposp q).1 (hposm q).2
  have hL : 0 < L := add_pos (hposm q).1 (hposp q).2
  -- Identify each point-source flank witness with the corresponding continuous half-mass.
  have hcone : ∀ u ∈ S, lower * D u ≤ N u ∧ N u ≤ upper * D u := by
    intro u hu
    have hwidth : d < delta := hd.trans_lt (by linarith)
    obtain ⟨a, _, _, ha, ⟨ru, lu, hru, hlu, rfl⟩, ⟨rl, ll, hrl, hll, rfl⟩, hau, hal⟩ :=
      hpoint r.1 (hr.trans hR'R) u (line_source_window_subset_cone (r := r') hwidth hu)
        q ⟨hs, hx, ht, hy, hgap⟩
    rw [right_recovery_integral_unique _ _ _ _ _ hru (hp q).1,
      left_recovery_integral_unique _ _ _ _ _ hlu (hm q).2] at hau
    rw [right_recovery_integral_unique _ _ _ _ _ hrl (hm q).1,
      left_recovery_integral_unique _ _ _ _ _ hll (hp q).2] at hal
    obtain ⟨_, _, hden, rfl⟩ := ha
    constructor
    · simpa only [lower, L, D, N, mul_assoc] using
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hden).mp hal) (f r u).2.le
    · simpa only [upper, U, D, N, mul_assoc] using
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).mp hau) (f r u).2.le
  -- Integrate the cone, keeping the two relative complement bounds.
  have hdata := hratio
  obtain ⟨_, _, hN, hD, hval⟩ := hdata
  have hNi : Integrable N volume := integrableOn_univ.mp hN.1
  have hDi : Integrable D volume := integrableOn_univ.mp hD.1
  have hDpos : 0 < ∫ u, D u := by simpa only [Measure.restrict_univ] using hD.2
  have hb := integral_ratio_bounds_of_complement volume S N D lower upper e e (∫ u, D u)
    measurableSet_Icc hNi hDi (fun u => line_green_mul_datum_nonneg g f r u _ _ hrt)
    (fun u => line_green_mul_datum_nonneg g f r u _ _ hrs) (by dsimp [lower]; positivity)
    (by dsimp [upper]; positivity) hDpos rfl hcone htailN htailD
  have hval' : ratio = (∫ u, N u) / (∫ u, D u) := by
    simpa only [Measure.restrict_univ] using hval
  rw [← hval'] at hb
  refine ⟨ratio, U, L, hratio, ⟨rp q, lm q, (hp q).1, (hm q).2, rfl⟩,
    ⟨rm q, lp q, (hm q).1, (hp q).2, rfl⟩, ?_, ?_⟩
  · -- The numerator tolerance uses the compact minimum and adds one upper factor.
    have hmq : m ≤ U := hmin ⟨hs, hx, ht, hy, hgap⟩
    have heU : e ≤ eps * (1 + eps) ^ 2 * U :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hmq (by positivity))
    calc
      ratio ≤ upper + e := hb.2
      _ ≤ (1 + eps) ^ 3 * U := by dsimp [upper]; nlinarith only [heU]
  · -- Retaining the central denominator costs at most one inverse factor.
    have hfac : (1 + eps)⁻¹ ≤ 1 - e := by
      have hid : 1 - eps / (1 + eps) = (1 + eps)⁻¹ := by
        field_simp
        ring
      rw [← hid]
      exact sub_le_sub_left (min_le_right _ _) 1
    calc
      (1 + eps) ^ (-4 : ℤ) * L = (1 + eps)⁻¹ * lower := by
        dsimp [lower]
        rw [show (-4 : ℤ) = -3 - 1 by decide, zpow_sub_one₀ (by positivity)]
        ac_rfl
      _ ≤ (1 - e) * lower := mul_le_mul_of_nonneg_right hfac (by dsimp [lower]; positivity)
      _ ≤ ratio := hb.1

/-- The uniform point limit of `extended_point_ratio_limit_provider` gives
the line limit of `eq:buslim2hat` by the compact-terminal estimate of KM-E12. -/
theorem line_ratio_limit_of_point_limit (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (nhds 0))
    (f : InitialDatum) (lam : ℝ) (hf : f ∈ initialDataClass lam)
    (C eps : ℝ) (hC : 0 < C) (heps : 0 < eps) (b : ContinuousCocycle)
    (hpoint : ∀ η : ℝ, 0 < η → ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
      ∀ r : ℝ, r ≤ R → ∀ u : ℝ, |u / r + lam| < delta →
        ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
          is_point_source_ratio g.1 r u q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
          |ratio - Real.exp (b q)| < η) :
    ∃ R' : ℝ, R' < 0 ∧ ∀ r : NonpositiveTime, r.1 ≤ R' →
      ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
        is_line_source_ratio g.1 f r q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
        |ratio - Real.exp (b q)| < eps := by
  -- Reuse the accepted uniform exponential bound on the endpoint box.
  obtain ⟨B, _, hB⟩ := cocycle_exp_bounded_on_ratio_box b C
  let e := eps / (4 * (1 + B))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨R, delta, _, hdelta, hlocal⟩ := hpoint (eps / 2) (by positivity)
  -- Keep the closed source interval in the strict cone and take one cutoff for both tails.
  obtain ⟨d, _, hd, hremote⟩ :=
    line_ratio_with_uniform_complement g hshape f lam hf C (delta / 2) e hC (by positivity) he
  obtain ⟨R', hR', hR'R, hR'C, htail⟩ := line_ratio_remote_threshold hremote R C hC
  refine ⟨R', hR', ?_⟩
  intro r hr q hq
  rcases hq with ⟨hs, hx, ht, hy⟩
  let r' : NegativeReal := ⟨r.1, hr.trans_lt hR'⟩
  have hrs : r.1 < q.1.1 := hr.trans_lt (hR'C.trans_le (abs_le.mp hs).1)
  have hrt : r.1 < q.2.1 := hr.trans_lt (hR'C.trans_le (abs_le.mp ht).1)
  obtain ⟨ratio, hratio, htailN, htailD⟩ :=
    htail r' hr _ _ _ _ hs hx ht hy hrs hrt
  let S := Icc ((lam - d) * |r.1|) ((lam + d) * |r.1|)
  let N := fun u => green g.1 r.1 u q.2.1 q.2.2 hrt * (f r u : ℝ)
  let D := fun u => green g.1 r.1 u q.1.1 q.1.2 hrs * (f r u : ℝ)
  let a := Real.exp (b q)
  have ha : 0 < a := Real.exp_pos _
  have haB : a ≤ B := hB q ⟨hs, hx, ht, hy⟩
  -- Multiply the point error by the positive Green denominator and the datum.
  have hcone : ∀ u ∈ S, |N u - a * D u| ≤ (eps / 2) * D u := by
    intro u hu
    have hwidth : d < delta := hd.trans_lt (by linarith)
    obtain ⟨pointRatio, hpratio, herr⟩ :=
      hlocal r.1 (hr.trans hR'R) u (line_source_window_subset_cone (r := r') hwidth hu)
        q ⟨hs, hx, ht, hy⟩
    obtain ⟨_, _, hden, hvalue⟩ := hpratio
    have hDnon : 0 ≤ D u := line_green_mul_datum_nonneg g f r u _ _ hrs
    have herr' := mul_le_mul_of_nonneg_right herr.le hDnon
    have hidentity : (pointRatio - a) * D u = N u - a * D u := by
      rw [hvalue]
      dsimp only [N, D]
      simp only [sub_mul, ← mul_assoc, div_mul_cancel₀ _ hden.ne']
    rw [← hidentity, abs_mul, abs_of_nonneg hDnon]
    exact herr'
  -- Apply the additive comparison and spend only half the remaining tolerance on tails.
  have hdata := hratio
  obtain ⟨_, _, hN, hD, hval⟩ := hdata
  have hDpos : 0 < ∫ u, D u := by simpa only [Measure.restrict_univ] using hD.2
  have hb := abs_integral_ratio_sub_le_of_complement volume S N D a (eps / 2) e e (∫ u, D u)
    measurableSet_Icc (integrableOn_univ.mp hN.1) (integrableOn_univ.mp hD.1)
    (fun u => line_green_mul_datum_nonneg g f r u _ _ hrt)
    (fun u => line_green_mul_datum_nonneg g f r u _ _ hrs) ha.le (by positivity) he.le he.le
    hDpos rfl hcone htailN htailD
  have hval' : ratio = (∫ u, N u) / (∫ u, D u) := by
    simpa only [Measure.restrict_univ] using hval
  rw [← hval'] at hb
  refine ⟨ratio, hratio, hb.trans_lt ?_⟩
  have hbudget : e * (1 + B) = eps / 4 := by
    dsimp only [e]
    field_simp
  have htolerance := mul_le_mul_of_nonneg_right haB he.le
  nlinarith only [hbudget, htolerance, heps]

end KPZErgodicity

end
