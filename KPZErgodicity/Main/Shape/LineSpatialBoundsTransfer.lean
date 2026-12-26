module

public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import KPZErgodicity.Main.Shape.SignedSpatialGrowth
public import KPZErgodicity.Main.Shape.LineRatioComparison
public import KPZErgodicity.Main.Shape.LineCentralMass
public import KPZErgodicity.Main.Shape.LineExteriorMass
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Frozen.Main.LineSpatialBounds.LineSpatialBoundMultiplier
public import KPZErgodicity.Main.Provider.SameTimeBounds.SameTimeFlankBounds

@[expose] public section

namespace KPZErgodicity

/-- A point-source ratio bound gives the corresponding weighted kernel bound.
Source: `is_point_source_ratio` and `l2p-bnds`. -/
theorem line_spatial_weighted_kernel_le
    (G : GreensCDRP.NormalizedGreenFunction) (r z t x y q u w : ℝ)
    (hrt : r < t) (hw : 0 ≤ w)
    (h : is_point_source_ratio G r z t x t y q) (hq : q ≤ u) :
    AppendixC.green G r z t y hrt * w ≤
      u * (AppendixC.green G r z t x hrt * w) := by
  -- Unpack the guarded ratio and multiply by the positive basepoint kernel.
  obtain ⟨_, _, hden, rfl⟩ := h
  have hk : AppendixC.green G r z t y hrt ≤
      u * AppendixC.green G r z t x hrt := (div_le_iff₀ hden).mp hq
  -- The datum is nonnegative, so it preserves the pointwise comparison.
  have hm := mul_le_mul_of_nonneg_right hk hw
  simpa only [mul_assoc] using hm


/-- On bounded times the radius-one dense shape controls the anchored spatial
error uniformly, including bounded endpoints. Source: `dense_cocycle_spatial_error_large`
(`bus:exp`) and `l2p-bnds`. -/
theorem line_spatial_anchored_error_bound (b : ContinuousCocycle) (mu C : ℝ)
    (hC : 0 ≤ C)
    (hshape : Filter.Tendsto (cocycleExpandingBoxError b mu 1) Filter.atTop (nhds 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t y : ℝ, |t| ≤ C →
      |b ((t, 0), (t, y)) - mu * y| ≤ |y| + K := by
  -- The shape estimate controls the error outside one large box.
  obtain ⟨A, hA, hlarge⟩ := dense_cocycle_spatial_error_large b mu hshape 1 zero_lt_one
  let B := max A C
  let S : Set (ℝ × ℝ) := Set.Icc (-B) B ×ˢ Set.Icc (-B) B
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous (fun q : ℝ × ℝ => |b ((q.1, 0), (q.1, q.2)) - mu * q.2|) := by
    fun_prop
  obtain ⟨M, hM⟩ := hS.bddAbove_image hc.continuousOn
  refine ⟨max C M, le_trans hC (le_max_left _ _), ?_⟩
  intro t y ht
  by_cases h : A ≤ max |t| |y|
  · have hh := hlarge t y h
    simp only [cocycleShapeError, sub_self, mul_zero, sub_zero, one_mul] at hh
    have hbound : |t| ≤ max C M := ht.trans (le_max_left _ _)
    linarith
  · -- Continuity supplies a finite bound on the remaining compact box.
    have htB : |t| ≤ B := ht.trans (le_max_right _ _)
    have hyB : |y| ≤ B := (le_max_right _ _).trans ((le_of_lt (lt_of_not_ge h)).trans (le_max_left _ _))
    have hp : (t, y) ∈ S := ⟨abs_le.mp htB, abs_le.mp hyB⟩
    have hm := hM ⟨(t, y), hp, rfl⟩
    exact hm.trans (le_trans (le_max_right _ _) (le_add_of_nonneg_left (abs_nonneg y)))


/-- Additivity recenters the radius-one shape estimate at a bounded basepoint.
The ordered slope controls the unbounded direction; the opposite direction is
bounded by the basepoint. Source: `dense_cocycle_spatial_error_large` (`bus:exp`)
and `l2p-bnds`. -/
theorem line_spatial_cocycle_lower (b : ContinuousCocycle) (mu lam C : ℝ)
    (hC : 0 ≤ C)
    (hshape : Filter.Tendsto (cocycleExpandingBoxError b mu 1) Filter.atTop (nhds 0))
    (hadd : ∀ a c d, b (a,c) + b (c,d) = b (a,d)) :
    ∃ K : ℝ, ∀ t x y : ℝ, |t| ≤ C → |x| ≤ C →
      ((lam ≤ mu ∧ x < y) ∨ (mu ≤ lam ∧ y < x)) →
      -(|lam| + 1) * |y| - K ≤ b ((t,x),(t,y)) := by
  obtain ⟨K₀, _, herror⟩ := line_spatial_anchored_error_bound b mu C hC hshape
  refine ⟨2 * K₀ + (2 * |mu| + 1) * C, ?_⟩
  intro t x y ht hx hdir
  -- Subtract the bounded-basepoint increment using cocycle additivity.
  have hy := abs_le.mp (herror t y ht)
  have hx' := abs_le.mp (herror t x ht)
  have ha := hadd (t,0) (t,x) (t,y)
  have hmx : mu * x ≤ |mu| * C := by
    calc
      mu * x ≤ |mu * x| := le_abs_self _
      _ = |mu| * |x| := abs_mul _ _
      _ ≤ |mu| * C := mul_le_mul_of_nonneg_left hx (abs_nonneg mu)
  have hmy : -(|mu| * |y|) ≤ mu * y := by
    have h := neg_abs_le (mu * y)
    simpa only [abs_mul] using h
  have hlamy : -(|lam| * |y|) ≤ lam * y := by
    have h := neg_abs_le (lam * y)
    simpa only [abs_mul] using h
  -- Slope order handles the unbounded direction; the other range lies within C.
  rcases hdir with ⟨horder, hxy⟩ | ⟨horder, hyx⟩
  · by_cases hsign : 0 ≤ y
    · have hs := mul_le_mul_of_nonneg_right horder hsign
      nlinarith only [hy.1, hx'.2, ha, hmx, hs, hlamy, hx, mul_nonneg (abs_nonneg mu) hC]
    · have hyC : |y| ≤ C := by
        rw [abs_of_neg (lt_of_not_ge hsign)]
        have := (abs_le.mp hx).1
        linarith
      have hb := mul_le_mul_of_nonneg_left hyC (abs_nonneg mu)
      nlinarith only [hy.1, hx'.2, ha, hmx, hmy, hb, abs_nonneg lam, abs_nonneg y, hx, mul_nonneg (abs_nonneg mu) hC, mul_nonneg (abs_nonneg lam) (abs_nonneg y)]
  · by_cases hsign : y ≤ 0
    · have hs := mul_le_mul_of_nonpos_right horder hsign
      nlinarith only [hy.1, hx'.2, ha, hmx, hs, hlamy, hx, mul_nonneg (abs_nonneg mu) hC]
    · have hyC : |y| ≤ C := by
        rw [abs_of_pos (lt_of_not_ge hsign)]
        have := (abs_le.mp hx).2
        linarith
      have hb := mul_le_mul_of_nonneg_left hyC (abs_nonneg mu)
      nlinarith only [hy.1, hx'.2, ha, hmx, hmy, hb, abs_nonneg lam, abs_nonneg y, hx, mul_nonneg (abs_nonneg mu) hC, mul_nonneg (abs_nonneg lam) (abs_nonneg y)]


/-- The same-time flank event, projected Green shape, and actual dense cocycle
shape and additivity hold simultaneously under the supplied Cesàro law.
Sources: `same_time_flank_bounds_provider`, `cesaro_flank_shape_events`, and
`cesaro_limit_cocycle_completed_ae` (`l2p-bnds`). -/
theorem line_spatial_bounds_events
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : MeasureTheory.Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : MeasureTheory.Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    ∃ delta : (kappa mu : D) → (kappa : ℝ) < mu →
        (eps C : Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      ∀ᵐ p ∂extendedProbability ν,
        (∃ hp : green_positive (Z p.1),
          Filter.Tendsto (greenExpandingBoxError ⟨Z p.1, hp⟩ 1) Filter.atTop (nhds 0)) ∧
        (∀ l : D, Filter.Tendsto (cocycleExpandingBoxError (extendedBusemann p l) l 1)
          Filter.atTop (nhds 0)) ∧
        (∀ l : D, ∀ a b c : ℝ × ℝ,
          extendedBusemann p l (a,b) + extendedBusemann p l (b,c) =
            extendedBusemann p l (a,c)) ∧
        (∀ (kappa mu : D) (hkm : (kappa : ℝ) < mu) (eps C : Set.Ioi (0 : ℝ)),
          ∃ R : Set.Iio (-C.1),
            ∀ lam ∈ Set.Icc ((kappa : ℝ) + eps.1) ((mu : ℝ) - eps.1),
              ∀ t ∈ Set.Icc (-C.1) C.1, ∀ x ∈ Set.Icc (-C.1) C.1,
                ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ,
                  |z / r + lam| < (delta kappa mu hkm eps C).1 →
                    (∀ y : ℝ, x < y → ∃ ratio : ℝ,
                      is_point_source_ratio (Z p.1) r z t x t y ratio ∧
                      ratio ≤ (1 + eps.1) *
                        Real.exp (extendedBusemann p mu ((t,x),(t,y)))) ∧
                    (∀ y : ℝ, y < x → ∃ ratio : ℝ,
                      is_point_source_ratio (Z p.1) r z t x t y ratio ∧
                      ratio ≤ (1 + eps.1) *
                        Real.exp (extendedBusemann p kappa ((t,x),(t,y))))) := by
  -- Keep the original flank witness and pull the two shapes to the same law.
  obtain ⟨delta, hflank⟩ := same_time_flank_bounds_provider ι P W hW hrecall
    Z hZ BM hBM D hdense ν hconstructed
  obtain ⟨hgreen, hshape⟩ := cesaro_flank_shape_events ι P W hW hrecall
    Z hZ BM hBM D ν hconstructed
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : MeasureTheory.IsProbabilityMeasure ν := hprob
  have hadd := cesaro_limit_cocycle_completed_ae ι P BM D U hr hk ν S hS hw
  refine ⟨delta, ?_⟩
  -- Intersect before choosing any slopes, endpoints, or tolerances.
  filter_upwards [hgreen, hshape, hadd, hflank] with p hg hs ha hf
  exact ⟨hg, hs, fun l => (ha l).1, hf⟩


/-- The printed exponential multiplier absorbs the exterior rate after the
comparison cocycle has been bounded below. Source: `l2p-bnds` (KM-E13). -/
theorem line_spatial_exterior_absorption (eps lam y K b tail : ℝ)
    (heps : 0 ≤ eps)
    (hb : -(|lam| + 1) * |y| - K ≤ b)
    (htail : tail ≤ (1 + eps) * eps *
      (Real.exp (-K) * Real.exp ((|lam| + 2) * |y|))) :
    tail ≤ (1 + eps) * eps *
      (Real.exp (2 * (|lam| + 5) * |y|) * Real.exp b) := by
  -- The lower cocycle bound pays for the exterior spatial growth and the constant.
  have he : -K + (|lam| + 2) * |y| ≤ 2 * (|lam| + 5) * |y| + b := by
    have hp := mul_nonneg (abs_nonneg lam) (abs_nonneg y)
    have hy := abs_nonneg y
    nlinarith only [hb, hp, hy]
  have hexp := Real.exp_le_exp.mpr he
  rw [Real.exp_add, Real.exp_add] at hexp
  exact htail.trans (mul_le_mul_of_nonneg_left hexp (by positivity))


/-- A strict exterior rate gap bounds exterior mass relative to the central
mass at the bounded basepoint. Source: `line_central_mass` and
`line_exterior_mass` (`l2p-bnds`, KM-E13). -/
theorem line_spatial_exterior_ratio (A gamma eta a beta y δ N D : ℝ)
    (hD : Real.exp ((A - eta) * a) ≤ D)
    (hN : N ≤ Real.exp ((A - gamma) * a + beta * |y|))
    (hsmall : Real.exp (-(gamma - eta) * a) ≤ δ) :
    N / D ≤ δ * Real.exp (beta * |y|) := by
  -- Divide by the central lower bound at the bounded basepoint.
  have hDpos : 0 < D := (Real.exp_pos _).trans_le hD
  have hratio : N / D ≤ Real.exp (-(gamma - eta) * a + beta * |y|) := by
    apply (div_le_iff₀ hDpos).2
    have hm := mul_le_mul_of_nonneg_left hD (Real.exp_nonneg (-(gamma - eta) * a + beta * |y|))
    have heq : Real.exp (-(gamma - eta) * a + beta * |y|) *
        Real.exp ((A - eta) * a) = Real.exp ((A - gamma) * a + beta * |y|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq] at hm
    exact hN.trans hm
  -- The remaining exponential decays at the rate gap.
  rw [Real.exp_add] at hratio
  exact hratio.trans (mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _))


/-- Integrating the cone comparison and the exterior numerator bound controls
its full ratio to the basepoint mass. Source: `integral_ratio_bounds_of_complement`
(`l2p-bnds`, KM-E13). -/
theorem line_spatial_integral_comparison
    (s : Set ℝ) (f g : ℝ → ℝ) (u ε D : ℝ)
    (hs : MeasurableSet s) (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g)
    (hfn : ∀ z, 0 ≤ f z) (hgn : ∀ z, 0 ≤ g z)
    (hu : 0 ≤ u) (hD : 0 < D) (hDval : ∫ z, g z = D)
    (hcone : ∀ z ∈ s, f z ≤ u * g z)
    (hN : ∫ z in sᶜ, f z ≤ ε * D) :
    (∫ z, f z) / D ≤ u + ε := by
  -- Set the lower cone coefficient to zero and retain the actual denominator tail.
  have hG : (∫ z in sᶜ, g z) ≤ ((∫ z in sᶜ, g z) / D) * D := by
    rw [div_mul_cancel₀ _ hD.ne']
  have hc := integral_ratio_bounds_of_complement MeasureTheory.volume s f g 0 u ε
    ((∫ z in sᶜ, g z) / D) D hs hf hg hfn hgn (le_refl 0) hu hD hDval
    (fun z hz => ⟨by simpa only [zero_mul] using hfn z, hcone z hz⟩) hN hG
  exact hc.2


/-- A locally integrable datum and an integrable exterior give a positive finite
full Green superposition at an unrestricted terminal position. Source:
`green_mul_initial_datum_integrableOn_Icc` and `line_exterior_mass`
(`l2p-bnds`, KM-E13). -/
theorem line_spatial_positive_finite_integral
    (g : PositiveGreenFunction) (f : AppendixC.InitialDatum) (r : AppendixC.NegativeReal)
    (t y l u : ℝ) (hrt : (r : ℝ) < t)
    (hlocal : MeasureTheory.LocallyIntegrable
      (fun z => (f ⟨r, r.property.le⟩ z : ℝ)) MeasureTheory.volume)
    (hext : MeasureTheory.IntegrableOn
      (fun z => AppendixC.green g.1 r z t y hrt * (f ⟨r, r.property.le⟩ z : ℝ))
      (Set.Icc l u)ᶜ MeasureTheory.volume) :
    AppendixC.positive_finite_integral
      (fun z => AppendixC.green g.1 r z t y hrt * (f ⟨r, r.property.le⟩ z : ℝ)) Set.univ := by
  -- Local integrability and kernel continuity control the compact source interval.
  have hcentral := green_mul_initial_datum_integrableOn_Icc g f r t y l u hrt hlocal
  let F : ℝ → ℝ := fun z => AppendixC.green g.1 r z t y hrt * (f ⟨r, r.property.le⟩ z : ℝ)
  have hi : MeasureTheory.Integrable F := by
    have h := MeasureTheory.integrableOn_union.mpr ⟨hcentral, hext⟩
    simpa only [Set.union_compl_self, MeasureTheory.integrableOn_univ] using h
  -- Strict positivity of both factors makes the full integral positive.
  have hp (z : ℝ) : 0 < F z := by
    have hg := tiltedVelocityIntegrand_pos g 0 r t y z hrt
    simp only [tiltedVelocityIntegrand, zero_mul, Real.exp_zero, mul_one] at hg
    exact mul_pos hg (f ⟨r, r.property.le⟩ z).property
  have hs : Function.support F = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hp z).ne'
  refine ⟨?_, ?_⟩
  · simpa only [MeasureTheory.integrableOn_univ] using hi
  · have hpos : 0 < ∫ z, F z := by
      apply (MeasureTheory.integral_pos_iff_support_of_nonneg (fun z => (hp z).le) hi).2
      rw [hs]
      simp
    simpa only [MeasureTheory.Measure.restrict_univ] using hpos


/-- The closed source cone lies inside a wider strict comparison cone.
Source: `same_time_flank_bounds_provider` and `line_exterior_mass` (`l2p-bnds`). -/
theorem line_spatial_closed_cone_subset (lam d δ r z : ℝ)
    (hr : r < 0) (hdδ : d < δ)
    (hz : z ∈ Set.Icc ((lam - d) * |r|) ((lam + d) * |r|)) :
    |z / r + lam| < δ := by
  -- Divide the interval bounds by the positive magnitude of the source time.
  have ha : 0 < |r| := abs_pos.mpr hr.ne
  have hlo : lam - d ≤ z / |r| := (le_div_iff₀ ha).2 hz.1
  have hhi : z / |r| ≤ lam + d := (div_le_iff₀ ha).2 hz.2
  have heq : z / r + lam = -(z / |r| - lam) := by
    rw [abs_of_neg hr, div_neg]
    ring
  rw [heq, abs_neg, abs_lt]
  constructor <;> linarith


/-- Integrating a pointwise cone bound and an exterior rate gap gives the exact
line-source multiplier. The exterior mass is divided by the bounded basepoint
mass. Source: `line_central_mass`, `line_exterior_mass`, and
`integral_ratio_bounds_of_complement` (`l2p-bnds`, KM-E13). -/
theorem line_spatial_ratio_of_cone
    (g : PositiveGreenFunction) (f : AppendixC.InitialDatum) (r : AppendixC.NegativeReal)
    (t x y l u lam gamma eta K b : ℝ) (eps : Set.Ioi (0 : ℝ))
    (hrt : (r : ℝ) < t)
    (hlocal : MeasureTheory.LocallyIntegrable
      (fun z => (f ⟨r, r.property.le⟩ z : ℝ)) MeasureTheory.volume)
    (hext : ∀ v : ℝ, MeasureTheory.IntegrableOn
      (fun z => AppendixC.green g.1 r z t v hrt * (f ⟨r, r.property.le⟩ z : ℝ))
      (Set.Icc l u)ᶜ MeasureTheory.volume ∧
      (∫ z in (Set.Icc l u)ᶜ,
        AppendixC.green g.1 r z t v hrt * (f ⟨r, r.property.le⟩ z : ℝ)) ≤
        Real.exp ((lam ^ 2 / 2 - 1 / 24 - gamma) * |(r : ℝ)| + (|lam| + 2) * |v|))
    (hcentral : MeasureTheory.IntegrableOn
      (fun z => AppendixC.green g.1 r z t x hrt * (f ⟨r, r.property.le⟩ z : ℝ))
      (Set.Icc l u) MeasureTheory.volume ∧
      Real.exp ((lam ^ 2 / 2 - 1 / 24 - eta) * |(r : ℝ)|) ≤
        ∫ z in Set.Icc l u,
          AppendixC.green g.1 r z t x hrt * (f ⟨r, r.property.le⟩ z : ℝ))
    (hcone : ∀ z ∈ Set.Icc l u, ∃ q : ℝ,
      is_point_source_ratio g.1 r z t x t y q ∧ q ≤ (1 + eps.1) * Real.exp b)
    (hb : -(|lam| + 1) * |y| - K ≤ b)
    (hsmall : Real.exp (-(gamma - eta) * |(r : ℝ)|) ≤
      (1 + eps.1) * eps.1 * Real.exp (-K)) :
    ∃ ratio : ℝ, is_line_source_ratio g.1 f ⟨r, r.property.le⟩ t x t y ratio ∧
      ratio ≤ lineSpatialBoundMultiplier eps lam y * Real.exp b := by
  let F : ℝ → ℝ := fun z => AppendixC.green g.1 r z t y hrt * (f ⟨r, r.property.le⟩ z : ℝ)
  let G : ℝ → ℝ := fun z => AppendixC.green g.1 r z t x hrt * (f ⟨r, r.property.le⟩ z : ℝ)
  let S := Set.Icc l u
  let D := ∫ z, G z
  -- Compact and exterior integrability give positive finite numerator and denominator.
  have hcentralDef : MeasureTheory.IntegrableOn G S MeasureTheory.volume := by
    simpa only [G, S] using hcentral.1
  have hcentralFull : Real.exp ((lam ^ 2 / 2 - 1 / 24 - eta) * |(r : ℝ)|) ≤
      ∫ z in S, G z := by
    simpa only [G, S] using hcentral.2
  have hF := line_spatial_positive_finite_integral g f r t y l u hrt hlocal (hext y).1
  have hG := line_spatial_positive_finite_integral g f r t x l u hrt hlocal (hext x).1
  have hFi : MeasureTheory.Integrable F := by
    simpa only [AppendixC.positive_finite_integral, MeasureTheory.integrableOn_univ] using hF.1
  have hGi : MeasureTheory.Integrable G := by
    have h := MeasureTheory.integrableOn_union.mpr ⟨hcentralDef, (hext x).1⟩
    simpa only [S, Set.union_compl_self, MeasureTheory.integrableOn_univ, G] using h
  have hD : 0 < D := by
    simpa only [D, G, MeasureTheory.Measure.restrict_univ] using hG.2
  have hpos (v z : ℝ) : 0 ≤ AppendixC.green g.1 r z t v hrt *
      (f ⟨r, r.property.le⟩ z : ℝ) := by
    have hg := tiltedVelocityIntegrand_pos g 0 r t v z hrt
    simp only [tiltedVelocityIntegrand, zero_mul, Real.exp_zero, mul_one] at hg
    exact mul_nonneg hg.le (f ⟨r, r.property.le⟩ z).property.le
  -- The full basepoint mass dominates the central cone mass.
  have hcentralD : Real.exp ((lam ^ 2 / 2 - 1 / 24 - eta) * |(r : ℝ)|) ≤ D := by
    have hm := MeasureTheory.setIntegral_mono_set hGi.integrableOn
      (Filter.Eventually.of_forall (fun z => hpos x z))
      (Filter.Eventually.of_forall (Set.subset_univ S))
    simpa only [MeasureTheory.Measure.restrict_univ, D, G, S] using hcentralFull.trans hm
  -- Divide the unrestricted exterior numerator by this bounded-basepoint mass.
  have htail := line_spatial_exterior_ratio (lam ^ 2 / 2 - 1 / 24) gamma eta
    |(r : ℝ)| (|lam| + 2) y ((1 + eps.1) * eps.1 * Real.exp (-K))
    (∫ z in Sᶜ, F z) D hcentralD (hext y).2 hsmall
  have habsorb := line_spatial_exterior_absorption eps.1 lam y K b ((∫ z in Sᶜ, F z) / D)
    eps.2.le hb (by simpa only [mul_assoc] using htail)
  have hN : (∫ z in Sᶜ, F z) ≤
      ((1 + eps.1) * eps.1 *
        (Real.exp (2 * (|lam| + 5) * |y|) * Real.exp b)) * D :=
    (div_le_iff₀ hD).mp habsorb
  -- The pointwise same-time comparison integrates over the closed cone.
  have hpoint : ∀ z ∈ S, F z ≤ ((1 + eps.1) * Real.exp b) * G z := by
    intro z hz
    obtain ⟨q, hq, hqu⟩ := hcone z hz
    exact line_spatial_weighted_kernel_le g.1 r z t x y q _ _ hrt
      (f ⟨r, r.property.le⟩ z).property.le hq hqu
  have hratio := line_spatial_integral_comparison S F G ((1 + eps.1) * Real.exp b)
    ((1 + eps.1) * eps.1 * (Real.exp (2 * (|lam| + 5) * |y|) * Real.exp b))
    D measurableSet_Icc hFi hGi (hpos y) (hpos x) (mul_nonneg (add_nonneg (by norm_num) (le_of_lt eps.2)) (Real.exp_nonneg _)) hD rfl hpoint hN
  refine ⟨(∫ z, F z) / D, ⟨hrt, hrt, hF, hG, ?_⟩, ?_⟩
  · simp only [MeasureTheory.Measure.restrict_univ, D, F, G]
  · unfold lineSpatialBoundMultiplier
    convert hratio using 1; ring

end KPZErgodicity

end
