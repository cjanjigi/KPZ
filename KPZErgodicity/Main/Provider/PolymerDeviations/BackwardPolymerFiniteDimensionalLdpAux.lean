module

public import KPZErgodicity.Main.Busemann.OriginalRecoveryEvent
public import KPZErgodicity.Main.GreenReconstruction.OriginalBusemannPointTransfer
public import KPZErgodicity.Main.Provider.BusemannIntegralShape.BusemannIntegralShape
public import KPZErgodicity.Main.Shape.SameTimeFlankFromTail
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerFiniteDimensionalLdp
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal
private theorem velocityIntervalRate_univ (lam : ℝ) :
    velocityIntervalRate lam ⟨(⊥, ⊤), by simp⟩ = lam ^ 2 / 2 - 1 / 24 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, lam, by simp [velocityInterval], rfl⟩
    · rintro _ ⟨v, _, rfl⟩
      dsimp [integralQuadraticRate]
      nlinarith [sq_nonneg (v - lam)]
  · have h := integralQuadraticRate_le_velocityIntervalRate lam ⟨(⊥, ⊤), by simp⟩
      (v := lam) (by simp [velocityInterval])
    convert h using 1
    simp only [integralQuadraticRate]
    ring

/-- The Busemann exponent in Q-LDP has the spatial drift and the negative
whole-line normalization rate. Recovery identifies the normalizer in
int-shape, and the signed spatial bound controls the rebasing increment. -/
theorem backwardPolymer_cocycle_exponent_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (lam : ℝ) (sig : BusemannSign) (C eps : ℝ), 0 < C → 0 < eps →
        ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, L ≤ a →
          ∀ t ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C, ∀ v ∈ Set.Icc (-C) C,
            |B ω lam sig ((t, y), (-a, a * v)) -
              (lam * (a * v) - a * (lam ^ 2 / 2 - 1 / 24))| ≤ eps * a := by
  classical
  let : Countable rationalBusemannSlopes :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense rationalBusemannSlopes := Rat.denseRange_cast
  obtain ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, _, heq⟩ :=
    original_busemann_point_extension ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure BM := hBMprob
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure P.1 := P.2.1
  -- Retain the integral and spatial estimates on a single extension of the original field.
  have hint := busemann_integral_shape_provider ι P W hW hrecall Z hZ BM hBM
    rationalBusemannSlopes hdense ν hces F hF
  have hvel := signed_spatial_velocity_shape_ae ι P W hW hrecall Z hZ BM hBM
    rationalBusemannSlopes hdense ν hces F hF
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ (hint.and (hvel.and heq))
  obtain ⟨E, hEm, hEone, hE⟩ := original_busemann_signed_recovery_event P.1 W hW Z hZ B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hEa : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).2 hEone
  filter_upwards [hdesc, hEa, original_noise_busemann_additivity P.1 W Z B hB]
    with ω hω hωE hadd
  obtain ⟨c, hi, hv, hb⟩ := hω
  change F (ω, c) = B ω at hb
  intro lam sig C eps hC heps
  let I : VelocityInterval := ⟨(⊥, ⊤), by simp⟩
  obtain ⟨R, hR⟩ := hi lam sig I C hC (eps / 3) (by positivity)
  let η := eps / (3 * (1 + C ^ 2))
  obtain ⟨A, hA, hspatial⟩ := hv lam sig η (by dsimp [η]; positivity)
  let L := max A (max (-R.1) (3 * ((|lam| + 4) * C) / eps))
  refine ⟨L, hA.trans_le (le_max_left _ _), ?_⟩
  intro a ha t ht y hy v hvc
  have ha0 : 0 < a := hA.trans_le ((le_max_left _ _).trans ha)
  let r : Set.Iio (0 : ℝ) := ⟨-a, neg_lt_zero.mpr ha0⟩
  have hrR : r.1 ≤ R.1 := by
    have := ((le_max_left _ _).trans (le_max_right A _)).trans ha
    change -a ≤ R.1
    linarith
  obtain ⟨m, ⟨hrt, _, hm⟩, hmhi, hmlo⟩ := hR r hrR t ht y hy
  -- Recovery supplies the whole-line mass for this root and this signed cocycle.
  have hI : velocitySourceInterval I r = Set.univ := by
    ext w
    simp [velocitySourceInterval, velocityInterval, I]
  rw [hI, Measure.restrict_univ] at hm
  change m.1 = ∫ w, signedRecoveryIntegrand (Z ω) (F (ω, c) lam sig)
    r.1 0 r.1 t y hrt w at hm
  rw [hb] at hm
  have hmass := (hE ω hωE r.1 t r.1 0 y lam sig hrt).2.2
  have hlog : Real.log m.1 = B ω lam sig ((r.1, 0), (t, y)) := by
    rw [hm, ← hmass, Real.log_exp]
  have habsr : |r.1| = a := by dsimp [r]; rw [abs_neg, abs_of_pos ha0]
  have hrate : velocityIntervalRate lam I = lam ^ 2 / 2 - 1 / 24 :=
    velocityIntervalRate_univ lam
  rw [hlog, habsr, hrate] at hmhi hmlo
  have hyC : |y| ≤ C := abs_le.mpr hy
  have hscale : 3 * ((|lam| + 4) * C) / eps ≤ a :=
    ((le_max_right _ _).trans (le_max_right A _)).trans ha
  have hyterm : (|lam| + 4) * |y| ≤ eps / 3 * a := by
    have hmul := (div_le_iff₀ heps).mp hscale
    linarith [mul_le_mul_of_nonneg_left hyC (by positivity : 0 ≤ |lam| + 4)]
  have hnorm : |B ω lam sig ((r.1, 0), (t, y)) -
      a * (lam ^ 2 / 2 - 1 / 24)| ≤ 2 * (eps / 3) * a := by
    rw [abs_le]
    constructor <;> linarith
  -- Bound the spatial increment after the same rebase at the earliest time.
  have hspace := hspatial a ((le_max_left _ _).trans ha) v
  rw [hb] at hspace
  have hv2 : v ^ 2 ≤ C ^ 2 := by
    have habsv : |v| ≤ C := abs_le.mpr hvc
    rw [← sq_abs v]
    nlinarith [abs_nonneg v]
  have hηa : 0 ≤ η * a := by dsimp [η]; positivity
  have hηeq : η * a * (1 + C ^ 2) = eps / 3 * a := by
    dsimp [η]
    field_simp
  have hsmall := hspace.trans ((mul_le_mul_of_nonneg_left (by linarith :
    1 + v ^ 2 ≤ 1 + C ^ 2) hηa).trans_eq hηeq)
  have hsum := hadd lam sig r.1 0 t y r.1 (a * v)
  have hsplit : B ω lam sig ((t, y), (r.1, a * v)) -
      (lam * (a * v) - a * (lam ^ 2 / 2 - 1 / 24)) =
      (B ω lam sig ((r.1, 0), (r.1, a * v)) - lam * (a * v)) -
        (B ω lam sig ((r.1, 0), (t, y)) - a * (lam ^ 2 / 2 - 1 / 24)) := by
    linarith
  change |B ω lam sig ((t, y), (r.1, a * v)) - _| ≤ _
  rw [hsplit]
  exact (abs_sub _ _).trans ((add_le_add hsmall hnorm).trans_eq (by ring))

/-- The compact velocity estimate for one Green factor in Q-LDP follows from
green_shape_provider. Fixed offsets at the later endpoint allow the first edge
to end at the terminal point of the backward law. -/
theorem green_log_cost_on_velocity_box
    (z : PositiveGreenFunction) (hshape : Tendsto (greenExpandingBoxError z 1) atTop (𝓝 0))
    (α β t y C eps : ℝ) (hgap : β < α) (heps : 0 < eps) :
    ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, L ≤ a →
      ∀ u ∈ Set.Icc (-C) C, ∀ v ∈ Set.Icc (-C) C,
        ∀ h : -a * α < -a * β + t,
          |Real.log (GreensCDRP.sheGreen z.1 1
            ⟨(-a * α, -a * u, -a * β + t, -a * v + y), h⟩) / a +
            ((u - v) ^ 2 / (2 * (α - β)) + (α - β) / 24)| ≤ eps := by
  let Δ := α - β
  have hΔ : 0 < Δ := sub_pos.mpr hgap
  let U := Set.Icc (-C) C
  let : CompactSpace U := isCompact_iff_compactSpace.mp (show IsCompact U from isCompact_Icc)
  let H (b : ℝ) (w : U × U) : ℝ :=
    (w.1.1 - w.2.1 + y * b) ^ 2 / (2 * (Δ + t * b)) + (Δ + t * b) / 24
  let V : Set ℝ := {b | 0 < Δ + t * b}
  have hV : V ∈ 𝓝 (0 : ℝ) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt continuous_const (by fun_prop)
    · simpa [V] using hΔ
  have hH : ContinuousOn (Function.uncurry H) (V ×ˢ (Set.univ : Set (U × U))) := by
    refine (ContinuousOn.div (f := fun p : ℝ × (U × U) =>
      (p.2.1.1 - p.2.2.1 + y * p.1) ^ 2) (g := fun p => 2 * (Δ + t * p.1))
      (by fun_prop) (by fun_prop) ?_).add (by fun_prop)
    intro p hp
    have hs : 0 < Δ + t * p.1 := hp.1
    positivity
  -- The heat action varies continuously with the two offsets divided by a.
  have hcost := tendsto_inv_atTop_zero.eventually
    (Metric.tendstoUniformly_iff.mp (hH.tendstoUniformly (f := H) hV) (eps / 3) (by positivity))
  obtain ⟨K, _, hgreen⟩ := greenShapeLogError_le_coordinate_sum z hshape
    (eps / (3 * (1 + |α| + |β| + 2 * |C| + |t| + |y|))) (by positivity)
  obtain ⟨G, _, hpref⟩ := gaussian_log_prefactor_uniform (eps / (3 * Δ)) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hcost.and
    (eventually_ge_atTop (max 1 (max K (max (G / Δ) (2 * |t| / Δ))))))
  refine ⟨max 1 L, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a ha u hu v hv h
  obtain ⟨hact, haL⟩ := hL a ((le_max_right _ _).trans ha)
  have ha0 : 0 < a := zero_lt_one.trans_le ((le_max_left _ _).trans haL)
  let d := -a * β + t - (-a * α)
  have hd : d = a * Δ + t := by dsimp [d, Δ]; ring
  have hg : G ≤ a * Δ := (div_le_iff₀ hΔ).mp
    (((le_max_left _ _).trans (le_max_right K _)).trans ((le_max_right 1 _).trans haL))
  have ht : 2 * |t| ≤ a * Δ := (div_le_iff₀ hΔ).mp
    (((le_max_right _ _).trans (le_max_right K _)).trans ((le_max_right 1 _).trans haL))
  -- The Gaussian prefactor is sublinear on this range of time gaps.
  have hp := hpref (a * Δ) d hg (by linarith [hd, neg_abs_le t])
    (by linarith [hd, le_abs_self t, mul_pos ha0 hΔ])
  have hp' : |Real.log (Real.sqrt (2 * Real.pi * d))| / a ≤ eps / 3 := by
    apply (div_le_iff₀ ha0).2
    convert hp using 1
    field_simp
  -- Apply expanding-box shape to the four coordinates of the same Green factor.
  have hE := hgreen (-a * α) (-a * u) (-a * β + t) (-a * v + y) h.le
  let E := greenShapeLogError z ⟨(-a * α, -a * u, -a * β + t, -a * v + y), h.le⟩
  have hE' : |E| / a ≤ eps / 3 := by
    apply (div_le_iff₀ ha0).2
    have hu' := (abs_le.mpr hu).trans (le_abs_self C)
    have hv' := (abs_le.mpr hv).trans (le_abs_self C)
    have ha1 : 1 ≤ a := (le_max_left _ _).trans haL
    have hKa : K ≤ a := ((le_max_left _ _).trans (le_max_right 1 _)).trans haL
    have hcoords : K + |-a * α| + |-a * u| + |-a * β + t| + |-a * v + y| ≤
        a * (1 + |α| + |β| + 2 * |C| + |t| + |y|) := by
      have ht' := abs_add_le (-a * β) t
      have hy' := abs_add_le (-a * v) y
      simp only [abs_mul, abs_neg, abs_of_pos ha0] at ht' hy' ⊢
      nlinarith [mul_le_mul_of_nonneg_left hu' ha0.le, mul_le_mul_of_nonneg_left hv' ha0.le,
        le_mul_of_one_le_left (abs_nonneg t) ha1, le_mul_of_one_le_left (abs_nonneg y) ha1]
    exact hE.trans ((mul_le_mul_of_nonneg_left hcoords (by positivity)).trans_eq (by field_simp))
  -- Expand the log of the positive Green factor and combine the three errors.
  have hlog := log_tiltedVelocityIntegrand z 0 (-a * α) (-a * β + t)
    (-a * v + y) (-a * u) h
  simp only [tiltedVelocityIntegrand, zero_mul, Real.exp_zero, mul_one, add_zero] at hlog
  change Real.log (GreensCDRP.sheGreen z.1 1
    ⟨(-a * α, -a * u, -a * β + t, -a * v + y), h⟩) = _ at hlog
  let w : U × U := (⟨u, hu⟩, ⟨v, hv⟩)
  have hact' : |H a⁻¹ w - H 0 w| ≤ eps / 3 := by
    have hh := hact w
    rw [Real.dist_eq, abs_sub_comm] at hh
    exact hh.le
  have heq : ((-a * v + y - -a * u) ^ 2 / (2 * d) + d / 24) / a =
      H a⁻¹ w := by
    have hd0 : 0 < d := sub_pos.mpr h
    have hh : Δ + t * a⁻¹ = d / a := by rw [hd]; field_simp
    dsimp [H, w]
    rw [hh]
    field_simp
    ring
  have h0 : H 0 w = (u - v) ^ 2 / (2 * (α - β)) + (α - β) / 24 := by simp [H, w, Δ]
  rw [← h0]
  have hcombine : Real.log (GreensCDRP.sheGreen z.1 1
      ⟨(-a * α, -a * u, -a * β + t, -a * v + y), h⟩) / a + H 0 w =
      (-Real.log (Real.sqrt (2 * Real.pi * d)) / a + E / a) - (H a⁻¹ w - H 0 w) := by
    rw [hlog, ← heq]
    change (-Real.log _ - _ / (2 * d) - d / 24 + E) / a + H 0 w = _
    ring
  rw [hcombine]
  have hp'' : |-Real.log (Real.sqrt (2 * Real.pi * d)) / a| ≤ eps / 3 := by
    simpa only [abs_div, abs_neg, abs_of_pos ha0] using hp'
  have hE'' : |E / a| ≤ eps / 3 := by rwa [abs_div, abs_of_pos ha0]
  exact (abs_sub _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add hp'' hE'')) hact').trans (by linarith))
private theorem backwardPolymer_eval_eq_density
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) {r t y : ℝ} (hrt : r < t)
    (Q : BackwardPolymerLaw t) (hQ : is_backward_polymer z b lam sig t y Q) :
    Q.toMeasure.map (fun X => X ⟨r, hrt.le⟩) =
      volume.withDensity (fun w => ENNReal.ofReal
        (signedRecoveryIntegrand z (b lam sig) t y r t y hrt w)) := by
  -- Project the two-time mesh onto its single free coordinate.
  let s : Fin 2 → Set.Iic t := Fin.snoc (α := fun _ => Set.Iic t)
    (fun _ : Fin 1 => ⟨r, hrt.le⟩) ⟨t, le_rfl⟩
  have hs : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hrt
  have hlast : (s (Fin.last 1)).1 = t := by
    rw [show s (Fin.last 1) = ⟨t, le_rfl⟩ from Fin.snoc_last _ _]
  let f (X : BackwardPolymerPath t) (i : Fin 1) := X (s i.castSucc)
  have hf : Measurable f := Measurable.of_eval fun i => ContinuousMap.measurable_eval (s i.castSucc)
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hproj : (fun X : BackwardPolymerPath t => X ⟨r, hrt.le⟩) = e ∘ f := by
    funext X
    rfl
  have hd := hQ.2 1 s hs hlast
  change Q.toMeasure.map f = _ at hd
  have hdensity (u : Fin 1 → ℝ) :
      backwardPolymerMeshDensity z b lam sig t y 1 s hs u =
        signedRecoveryIntegrand z (b lam sig) t y r t y hrt (e u) := by
    simp only [backwardPolymerMeshDensity, Fin.prod_univ_one, backwardPolymerDensity,
      Fin.snoc_castSucc]
    rfl
  ext A hA
  rw [hproj, ← Measure.map_map e.measurable hf, hd, e.map_apply,
    withDensity_apply _ (e.measurable hA), withDensity_apply _ hA]
  simp_rw [hdensity]
  have hvol : Measure.map e (volume : Measure (Fin 1 → ℝ)) = volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).map_eq
  rw [← lintegral_map_equiv (μ := volume.restrict (e ⁻¹' A))
    (fun w => ENNReal.ofReal (signedRecoveryIntegrand z (b lam sig) t y r t y hrt w)) e,
    ← e.restrict_map, hvol]
private theorem backwardPolymer_velocityInterval_mass
    (z : PositiveGreenFunction) (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (I : VelocityInterval) (r : Set.Iio (0 : ℝ)) (t y : ℝ)
    (mass : Set.Ioi (0 : ℝ))
    (hI : is_busemann_velocity_integral z.1 b lam sig I r t y mass)
    (m : ℝ) (hm : Real.exp (b lam sig ((r.1, 0), (t, y))) = m)
    (hadd : ∀ w : ℝ, b lam sig ((r.1, 0), (t, y)) + b lam sig ((t, y), (r.1, w)) =
      b lam sig ((r.1, 0), (r.1, w)))
    (Q : BackwardPolymerLaw t) (hQ : is_backward_polymer z.1 b lam sig t y Q)
    (hrt : r.1 ≤ t) :
    Q.toMeasure {X | X ⟨r.1, hrt⟩ ∈ velocitySourceInterval I r} =
      ENNReal.ofReal (mass.1 / m) := by
  obtain ⟨hstrict, hInt, hmass⟩ := hI
  have hA : MeasurableSet (velocitySourceInterval I r) :=
    (measurableSet_velocityInterval I).preimage (measurable_id.div_const _)
  have hEval : Measurable (fun X : BackwardPolymerPath t => X ⟨r.1, hrt⟩) :=
    ContinuousMap.measurable_eval (⟨r.1, hrt⟩ : Set.Iic t)
  change Q.toMeasure ((fun X : BackwardPolymerPath t => X ⟨r.1, hrt⟩) ⁻¹'
    velocitySourceInterval I r) = _
  rw [← Measure.map_apply hEval hA, backwardPolymer_eval_eq_density z.1 b lam sig hstrict Q hQ,
    withDensity_apply _ hA]
  -- The cocycle identity turns the endpoint factor into the reciprocal full mass.
  have hmpos : 0 < m := hm ▸ Real.exp_pos _
  have hfun (w : ℝ) : signedRecoveryIntegrand z.1 (b lam sig) t y r.1 t y hstrict w =
      m⁻¹ * busemannVelocityIntegrand z.1 b lam sig r.1 t y hstrict w := by
    change _ = m⁻¹ * (GreensCDRP.sheGreen z.1 1 ⟨(r.1, w, t, y), hstrict⟩ *
      Real.exp (b lam sig ((r.1, 0), (r.1, w))))
    rw [← hadd w, Real.exp_add, hm]
    unfold signedRecoveryIntegrand
    field_simp
  have hnonneg (w : ℝ) : 0 ≤ busemannVelocityIntegrand z.1 b lam sig r.1 t y hstrict w :=
    (busemannVelocityIntegrand_pos z b lam sig r.1 t y w hstrict).le
  simp_rw [hfun, ENNReal.ofReal_mul (inv_nonneg.mpr hmpos.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hnonneg), ← hmass,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hmpos.le), div_eq_inv_mul]
private theorem velocityInterval_ratio_bound (a M lam y : ℝ)
    (ha : 1 ≤ a) (hy : 2 * ((|lam| + 4) * |y|) ≤ a)
    (m m₀ : Set.Ioi (0 : ℝ)) (J J₀ : VelocityInterval)
    (hgap : velocityIntervalRate lam J + (M + 4) ≤ velocityIntervalRate lam J₀)
    (hhi : Real.log m.1 ≤ a + (|lam| + 4) * |y| + a * velocityIntervalRate lam J)
    (hlo : -a - (|lam| + 4) * |y| + a * velocityIntervalRate lam J₀ ≤ Real.log m₀.1) :
    m.1 / m₀.1 ≤ Real.exp (-(M + 1) * a) := by
  have hamul := mul_le_mul_of_nonneg_left hgap (zero_le_one.trans ha)
  apply (Real.log_le_log_iff (div_pos m.2 m₀.2) (Real.exp_pos _)).mp
  rw [Real.log_div m.2.ne' m₀.2.ne', Real.log_exp]
  linarith

/-- At a fixed backward-polymer root, enlarging the velocity cone attains any
prescribed exponential rate in Q-LDP. The two half-line rates from int-shape
are compared to the full rate by velocityIntervalRate_flank_gaps. -/
private theorem backwardPolymer_exterior_decay_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (lam : ℝ) (sig : BusemannSign) (t y M : ℝ), 0 < M →
        ∃ D R : ℝ, 0 < D ∧ R < 0 ∧
          ∀ r : ℝ, r ≤ R → ∀ (hrt : r ≤ t) (Q : BackwardPolymerLaw t),
            is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              Q.toMeasure {X | D < |X ⟨r, hrt⟩ / r + lam|} ≤
                ENNReal.ofReal (Real.exp (-M * |r|)) := by
  classical
  let : Countable rationalBusemannSlopes :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense rationalBusemannSlopes := Rat.denseRange_cast
  obtain ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, _, heq⟩ :=
    original_busemann_point_extension ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure BM := hBMprob
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure P.1 := P.2.1
  -- Transfer all three integral estimates with field equality on the same fiber.
  have hint := busemann_integral_shape_provider ι P W hW hrecall Z hZ BM hBM
    rationalBusemannSlopes hdense ν hces F hF
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ (hint.and heq)
  have hgreen : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) :=
    cgh_green_positive_ae P.1 W hW Z hZ
  obtain ⟨E, hEm, hEone, hE⟩ := original_busemann_signed_recovery_event P.1 W hW Z hZ B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hEa : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).2 hEone
  filter_upwards [hdesc, hgreen, hEa, original_noise_busemann_additivity P.1 W Z B hB]
    with ω ⟨c, hi, hb⟩ hz hωE hadd
  change F (ω, c) = B ω at hb
  intro lam sig t y M hM
  let C := 1 + |t| + |y|
  have hC : 0 < C := by dsimp [C]; positivity
  have htC : t ∈ Set.Icc (-C) C := abs_le.mp (by dsimp [C]; linarith [abs_nonneg y])
  have hyC : y ∈ Set.Icc (-C) C := abs_le.mp (by dsimp [C]; linarith [abs_nonneg t])
  let δ := Real.sqrt (8 * (M + 4))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hgap : δ ^ 2 / 8 = M + 4 := by
    dsimp [δ]
    rw [Real.sq_sqrt (by positivity)]
    ring
  let J₀ : VelocityInterval := ⟨(⊥, ⊤), by simp⟩
  let J₁ : VelocityInterval := ⟨(⊥, (lam - δ / 2 : ℝ)), EReal.bot_lt_coe _⟩
  let J₂ : VelocityInterval := ⟨((lam + δ / 2 : ℝ), ⊤), EReal.coe_lt_top _⟩
  obtain ⟨hgap₁, hgap₂⟩ := velocityIntervalRate_flank_gaps lam lam δ hδ
  rw [hgap] at hgap₁ hgap₂
  obtain ⟨R₀, hR₀⟩ := hi lam sig J₀ C hC 1 one_pos
  obtain ⟨R₁, hR₁⟩ := hi lam sig J₁ C hC 1 one_pos
  obtain ⟨R₂, hR₂⟩ := hi lam sig J₂ C hC 1 one_pos
  let R := min R₀.1 (min R₁.1 (min R₂.1 (-(1 + 2 * ((|lam| + 4) * |y|)))))
  have hRneg : R < 0 := (min_le_left _ _).trans_lt R₀.2
  refine ⟨δ / 2, R, by positivity, hRneg, ?_⟩
  intro r hr hrt Q hQ
  let s : Set.Iio (0 : ℝ) := ⟨r, hr.trans_lt hRneg⟩
  obtain ⟨m₀, ⟨hst, _, hm₀⟩, _, hlo⟩ := hR₀ s (hr.trans (min_le_left _ _)) t htC y hyC
  obtain ⟨m₁, hm₁, hhi₁, _⟩ := hR₁ s
    (hr.trans ((min_le_right _ _).trans (min_le_left _ _))) t htC y hyC
  obtain ⟨m₂, hm₂, hhi₂, _⟩ := hR₂ s
    (hr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) t htC y hyC
  have hfull : velocitySourceInterval J₀ s = Set.univ :=
    Set.eq_univ_of_forall (fun w => by simp [velocitySourceInterval, velocityInterval, J₀])
  rw [hfull, Measure.restrict_univ] at hm₀
  change m₀.1 = ∫ w, signedRecoveryIntegrand (Z ω) (F (ω, c) lam sig) r 0 r t y hst w at hm₀
  rw [hb] at hm₀ hm₁ hm₂
  have hm₀exp : Real.exp (B ω lam sig ((r, 0), (t, y))) = m₀.1 :=
    (hE ω hωE r t r 0 y lam sig hst).2.2.trans hm₀.symm
  have hrY : r ≤ -(1 + 2 * ((|lam| + 4) * |y|)) :=
    hr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have haY : 2 * ((|lam| + 4) * |y|) ≤ |r| := by rw [abs_of_neg s.2]; linarith
  have ha : 1 ≤ |r| := by
    rw [abs_of_neg s.2]
    linarith [show 0 ≤ (|lam| + 4) * |y| by positivity]
  simp only [one_mul, neg_one_mul] at hlo hhi₁ hhi₂
  -- Apply the quadratic loss to the ratios with the common normalizer.
  have hbound₁ := velocityInterval_ratio_bound |r| M lam y ha haY m₁ m₀ J₁ J₀ hgap₁ hhi₁ hlo
  have hbound₂ := velocityInterval_ratio_bound |r| M lam y ha haY m₂ m₀ J₂ J₀ hgap₂ hhi₂ hlo
  have hp₁ := backwardPolymer_velocityInterval_mass ⟨Z ω, hz⟩ (B ω) lam sig J₁ s t y
    m₁ hm₁ m₀.1 hm₀exp (fun w => hadd lam sig r 0 t y r w) Q hQ hrt
  have hp₂ := backwardPolymer_velocityInterval_mass ⟨Z ω, hz⟩ (B ω) lam sig J₂ s t y
    m₂ hm₂ m₀.1 hm₀exp (fun w => hadd lam sig r 0 t y r w) Q hQ hrt
  -- Every path outside the cone belongs to one of the two half-line events.
  have hsub : {X : BackwardPolymerPath t | δ / 2 < |X ⟨r, hrt⟩ / r + lam|} ⊆
      {X | X ⟨r, hrt⟩ ∈ velocitySourceInterval J₁ s} ∪
        {X | X ⟨r, hrt⟩ ∈ velocitySourceInterval J₂ s} := by
    intro X hX
    change δ / 2 < |X ⟨r, hrt⟩ / r + lam| at hX
    rw [lt_abs] at hX
    have hdiv : X ⟨r, hrt⟩ / |r| = -(X ⟨r, hrt⟩ / r) := by rw [abs_of_neg s.2, div_neg]
    rcases hX with hX | hX
    · left
      change X ⟨r, hrt⟩ / |r| ∈ velocityInterval J₁
      simp only [velocityInterval, J₁, Set.mem_ofPred_eq, EReal.bot_lt_coe, EReal.coe_lt_coe_iff, true_and]
      linarith
    · right
      change X ⟨r, hrt⟩ / |r| ∈ velocityInterval J₂
      simp only [velocityInterval, J₂, Set.mem_ofPred_eq, EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true]
      linarith
  have hsum : Real.exp (-(M + 1) * |r|) + Real.exp (-(M + 1) * |r|) ≤ Real.exp (-M * |r|) := by
    have hh : 2 ≤ Real.exp |r| := by linarith [Real.add_one_le_exp |r|]
    calc
      _ = 2 * Real.exp (-(M + 1) * |r|) := by ring
      _ ≤ Real.exp |r| * Real.exp (-(M + 1) * |r|) :=
        mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hp₁, hp₂]
  exact (add_le_add (ENNReal.ofReal_le_ofReal hbound₁) (ENNReal.ofReal_le_ofReal hbound₂)).trans
    ((ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le).symm.le.trans (ENNReal.ofReal_le_ofReal hsum))

/-- Exponential tightness of the finite velocity mesh in Q-LDP follows by
applying the half-line estimates at every sampled time and taking their union. -/
theorem polymerDeviationLaw_exponential_tightness_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (t y lam : ℝ) (sig : BusemannSign) (k : ℕ) (τ : PolymerDeviationMesh k)
        (Q : BackwardPolymerLaw t),
        is_backward_polymer (Z ω) (B ω) lam sig t y Q →
        ∀ M : ℝ, 0 < M → ∃ K : Set (Fin k → ℝ), IsCompact K ∧
          ∀ᶠ r in polymerDeviationScaleFilter t k τ,
            (polymerDeviationLaw t k τ r Q).toMeasure Kᶜ ≤
              ENNReal.ofReal (Real.exp (-M * |r.1|)) := by
  classical
  filter_upwards [backwardPolymer_exterior_decay_ae ι P W hW hrecall Z hZ B hB] with ω hω
  intro t y lam sig k τ Q hQ M hM
  let θ (i : Fin k) := τ.1 i.succ
  have hθ (i : Fin k) : 0 < θ i := by
    simpa only [θ, τ.2.1] using τ.2.2 (Fin.succ_pos i)
  -- At time θᵢ r the speed is θᵢ |r|, so choose the rate in that time scale.
  choose D R _hD _hR htail using fun i : Fin k =>
    hω lam sig t y ((M + 1) / θ i) (div_pos (by positivity) (hθ i))
  let K : Set (Fin k → ℝ) :=
    Set.pi Set.univ (fun i => Set.Icc ((-D i - lam) * θ i) ((D i - lam) * θ i))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨K, hK, ?_⟩
  have hscale : Tendsto (fun r : PolymerDeviationScale t k τ => r.1)
      (polymerDeviationScaleFilter t k τ) atBot := tendsto_comap
  have hrθ : ∀ᶠ r in polymerDeviationScaleFilter t k τ, ∀ i, θ i * r.1 ≤ R i :=
    eventually_all.2 fun i => (hscale.const_mul_atBot (hθ i)).eventually (eventually_le_atBot (R i))
  have hrk := (tendsto_abs_atBot_atTop.comp hscale).eventually (eventually_ge_atTop (k : ℝ))
  filter_upwards [hrθ, hrk] with r hr hrk
  change (k : ℝ) ≤ |r.1| at hrk
  let f := polymerDeviationVector t k τ r
  let A (i : Fin k) : Set (BackwardPolymerPath t) :=
    {X | D i < |X ⟨θ i * r.1, r.2.2 i⟩ / (θ i * r.1) + lam|}
  have hf : Measurable f := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval (⟨θ i * r.1, r.2.2 i⟩ : Set.Iic t)).div_const _
  have hsub : f ⁻¹' Kᶜ ⊆ ⋃ i, A i := by
    intro X hX
    by_contra! hX'
    apply hX
    intro i _
    have hi : ¬ D i < |X ⟨θ i * r.1, r.2.2 i⟩ / (θ i * r.1) + lam| := by
      intro hi
      exact hX' (Set.mem_iUnion.2 ⟨i, hi⟩)
    have hdiv : X ⟨θ i * r.1, r.2.2 i⟩ / (θ i * r.1) = f X i / θ i := by
      change _ = (X ⟨θ i * r.1, r.2.2 i⟩ / r.1) / θ i
      rw [div_div]
      exact congrArg (fun d => X ⟨θ i * r.1, r.2.2 i⟩ / d) (mul_comm _ _)
    rw [hdiv] at hi
    obtain ⟨hlo, hhi⟩ := abs_le.mp (le_of_not_gt hi)
    exact ⟨(le_div_iff₀ (hθ i)).mp (by linarith), (div_le_iff₀ (hθ i)).mp (by linarith)⟩
  have hAi (i : Fin k) : Q.toMeasure (A i) ≤ ENNReal.ofReal (Real.exp (-(M + 1) * |r.1|)) := by
    have hi := htail i (θ i * r.1) (hr i) (r.2.2 i) Q hQ
    rw [abs_mul, abs_of_pos (hθ i)] at hi
    have he : -((M + 1) / θ i) * (θ i * |r.1|) = -(M + 1) * |r.1| := by
      field_simp [(hθ i).ne']
    rwa [he] at hi
  -- A finite union costs only the mesh cardinality, absorbed by the rate margin.
  rw [polymerDeviationLaw, ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hK.isClosed.measurableSet.compl]
  calc
    _ ≤ ∑' i, Q.toMeasure (A i) := (measure_mono hsub).trans (measure_iUnion_le A)
    _ ≤ ∑' _ : Fin k, ENNReal.ofReal (Real.exp (-(M + 1) * |r.1|)) := ENNReal.tsum_le_tsum hAi
    _ = ENNReal.ofReal ((k : ℝ) * Real.exp (-(M + 1) * |r.1|)) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hcard : (k : ℝ) ≤ Real.exp |r.1| := hrk.trans (by linarith [Real.add_one_le_exp |r.1|])
      refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring
private theorem deviationLogProbability_le_iff {t : ℝ} {k : ℕ} {τ : PolymerDeviationMesh k}
    (r : PolymerDeviationScale t k τ) (Q : BackwardPolymerLaw t) (A : Set (Fin k → ℝ)) (b : ℝ) :
    polymerDeviationLogProbability t k τ r Q A ≤ (b : EReal) ↔
      (polymerDeviationLaw t k τ r Q).toMeasure A ≤ ENNReal.ofReal (Real.exp (|r.1| * b)) := by
  have ha : 0 < |r.1| := abs_pos.mpr (ne_of_lt r.2.1)
  have hc : ((|r.1|⁻¹ : ℝ) : EReal) * ↑(|r.1| * b) = ↑b := by
    rw [← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  rw [← ENNReal.log_strictMono.le_iff_le, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  constructor
  · intro h
    have hh := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr ha.le)
    rwa [polymerDeviationLogProbability, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne',
      EReal.coe_one, one_mul, ← EReal.coe_mul] at hh
  · intro h
    have hh := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr ha.le))
    rwa [hc] at hh

/-- The closed-set upper bound of Q-LDP follows from the compact bound
and exponential tightness, using the argument of the cited Theorem 2.19. -/
theorem polymerDeviationLaw_closed_upper {t : ℝ} {k : ℕ}
    (τ : PolymerDeviationMesh k) (lam : ℝ) (Q : BackwardPolymerLaw t)
    (hcompact : ∀ K : Set (Fin k → ℝ), IsCompact K →
      limsup (fun r => polymerDeviationLogProbability t k τ r Q K)
        (polymerDeviationScaleFilter t k τ) ≤ -(⨅ u ∈ K, (polymerDeviationRate k τ lam u : EReal)))
    (htight : ∀ M : ℝ, 0 < M → ∃ K : Set (Fin k → ℝ), IsCompact K ∧
      ∀ᶠ r in polymerDeviationScaleFilter t k τ,
        (polymerDeviationLaw t k τ r Q).toMeasure Kᶜ ≤ ENNReal.ofReal (Real.exp (-M * |r.1|))) :
    ∀ A : Set (Fin k → ℝ), IsClosed A →
      limsup (fun r => polymerDeviationLogProbability t k τ r Q A)
        (polymerDeviationScaleFilter t k τ) ≤ -(⨅ u ∈ A, (polymerDeviationRate k τ lam u : EReal)) := by
  intro A hA
  by_contra! hbad
  obtain ⟨m, hml, hmu⟩ := EReal.lt_iff_exists_real_btwn.mp hbad
  obtain ⟨b, hbl, hbu⟩ := EReal.lt_iff_exists_real_btwn.mp hml
  have hbm := EReal.coe_lt_coe_iff.mp hbu
  obtain ⟨K, hK, htail⟩ := htight (|b| + 1) (by positivity)
  have hInf : (⨅ u ∈ A, (polymerDeviationRate k τ lam u : EReal)) ≤
      ⨅ u ∈ A ∩ K, (polymerDeviationRate k τ lam u : EReal) :=
    le_iInf fun u => le_iInf fun hu => iInf₂_le u hu.1
  have hsmall := eventually_lt_of_limsup_lt
    (((hcompact (A ∩ K) (hK.inter_left hA)).trans (EReal.neg_le_neg_iff.mpr hInf)).trans_lt hbl)
  have hscale : Tendsto (fun r : PolymerDeviationScale t k τ => r.1)
      (polymerDeviationScaleFilter t k τ) atBot := tendsto_comap
  have hlarge := (tendsto_abs_atBot_atTop.comp hscale).eventually
    (eventually_ge_atTop (1 / (m - b)))
  apply hmu.not_ge (limsup_le_of_le (h := ?_))
  filter_upwards [hsmall, htail, hlarge] with r hr ht hl
  have hpart := (deviationLogProbability_le_iff r Q (A ∩ K) b).mp hr.le
  have hout : Real.exp (-(|b| + 1) * |r.1|) ≤ Real.exp (|r.1| * b) := by
    rw [mul_comm |r.1| b]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [neg_abs_le b]) (abs_nonneg _))
  have hcover : A ⊆ (A ∩ K) ∪ Kᶜ := fun u hu =>
    (em (u ∈ K)).elim (fun h => Or.inl ⟨hu, h⟩) Or.inr
  apply (deviationLogProbability_le_iff r Q A m).mpr
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans
    ((add_le_add hpart (ht.trans (ENNReal.ofReal_le_ofReal hout))).trans ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hgap : 1 ≤ |r.1| * (m - b) := (div_le_iff₀ (sub_pos.mpr hbm)).mp hl
  calc
    _ = 2 * Real.exp (|r.1| * b) := by ring
    _ ≤ Real.exp (|r.1| * (m - b)) * Real.exp (|r.1| * b) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (|r.1| * (m - b))]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KPZErgodicity
end
