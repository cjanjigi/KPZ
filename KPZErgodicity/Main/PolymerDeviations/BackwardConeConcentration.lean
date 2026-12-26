module

public import KPZErgodicity.Main.GreenReconstruction.OriginalBusemannPointTransfer
public import KPZErgodicity.Main.Shape.SameTimeFlankFromTail
public import KPZErgodicity.Main.Busemann.OriginalRecoveryEvent
public import KPZErgodicity.Main.Provider.BusemannIntegralShape.BusemannIntegralShape
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The integral shape bounds of `int-shape` hold simultaneously for the
original-noise field, by `busemann_integral_shape_provider` and the fiber transfer
of `cor:what->w`. -/
theorem original_busemann_integral_shape
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ (mu : ℝ) (sig : BusemannSign)
      (I : VelocityInterval) (C : ℝ), 0 < C → ∀ eps : ℝ, 0 < eps →
        ∃ R : Set.Iio (0 : ℝ), ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
          ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
            ∃ mass : Set.Ioi (0 : ℝ),
              is_busemann_velocity_integral (Z ω) (B ω) mu sig I r t x mass ∧
              Real.log mass.1 ≤ eps * |r.1| + (|mu| + 4) * |x| +
                |r.1| * velocityIntervalRate mu I ∧
              -eps * |r.1| - (|mu| + 4) * |x| + |r.1| * velocityIntervalRate mu I ≤
                Real.log mass.1 := by
  classical
  let : Countable rationalBusemannSlopes :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense rationalBusemannSlopes := Rat.denseRange_cast
  obtain ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, _, heq⟩ :=
    original_busemann_point_extension ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure BM := hBMprob
  let : IsProbabilityMeasure ν := hν
  -- Transfer the integral shape and field equality on one extended fiber.
  have hshape := busemann_integral_shape_provider ι P W hW hrecall Z hZ BM hBM
    rationalBusemannSlopes hdense ν hces F hF
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ (hshape.and heq)
  filter_upwards [hdesc] with ω hω
  obtain ⟨c, hc, he⟩ := hω
  change F (ω, c) = B ω at he
  rw [he] at hc
  exact hc

private theorem one_coordinate_withDensity (f : ℝ → ℝ≥0∞) :
    Measure.map (fun u : Fin 1 → ℝ => u 0)
      (volume.withDensity (fun u : Fin 1 → ℝ => f (u 0))) =
    volume.withDensity f := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hp : MeasurePreserving e volume volume := volume_preserving_piUnique _
  ext S hS
  change (Measure.map e (volume.withDensity (fun u => f (e u)))) S = _
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS]
  have he := hp.lintegral_map_equiv (S.indicator f) e
  rw [← lintegral_indicator (e.measurable hS), ← lintegral_indicator hS]
  convert he.symm using 1
  apply lintegral_congr
  intro u
  by_cases h : e u ∈ S <;> simp [h]

private theorem backward_polymer_one_time_mesh
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (r t y : ℝ) (hrt : r < t)
    (Q : BackwardPolymerLaw t) (hQ : is_backward_polymer z b lam sig t y Q) :
    Q.toMeasure.map (fun X => fun _ : Fin 1 => X ⟨r, hrt.le⟩) =
      volume.withDensity (fun u => ENNReal.ofReal
        (backwardPolymerDensity z b lam sig r t hrt (u 0) y)) := by
  let τ : Fin 2 → Set.Iic t := ![⟨r, hrt.le⟩, ⟨t, show t ∈ Set.Iic t from le_refl t⟩]
  have hτ : StrictMono τ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [τ]
    exact hrt
  have hm := hQ.2 1 τ hτ (by rfl)
  -- The sole mesh factor is the one-time density.
  convert hm using 1
  · congr 1
    funext X i
    fin_cases i
    rfl
  · congr 1
    funext u
    simp [τ, backwardPolymerMeshDensity, Fin.snoc]

/-- The one-time marginal of `is_backward_polymer` has the density from its
one-point mesh, as used in `Q-LDP`. -/
theorem backward_polymer_one_time_marginal
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (r t y : ℝ) (hrt : r < t)
    (Q : BackwardPolymerLaw t) (hQ : is_backward_polymer z b lam sig t y Q) :
    Q.toMeasure.map (fun X => X ⟨r, hrt.le⟩) =
      volume.withDensity (fun w => ENNReal.ofReal
        (backwardPolymerDensity z b lam sig r t hrt w y)) := by
  have hm := backward_polymer_one_time_mesh z b lam sig r t y hrt Q hQ
  have heval : Measurable (fun X : BackwardPolymerPath t =>
      fun _ : Fin 1 => X ⟨r, hrt.le⟩) :=
    Measurable.of_eval (fun _ => ContinuousMap.measurable_eval _)
  have hcoord : Measurable (fun u : Fin 1 → ℝ => u 0) := measurable_pi_apply 0
  have hmap := congrArg (Measure.map (fun u : Fin 1 → ℝ => u 0)) hm
  rw [Measure.map_map hcoord heval] at hmap
  have hpush := one_coordinate_withDensity (fun w => ENNReal.ofReal
    (backwardPolymerDensity z b lam sig r t hrt w y))
  change Q.toMeasure.map (fun X => X ⟨r, hrt.le⟩) = _ at hmap
  exact hmap.trans hpush


private theorem exterior_mass_exponential
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (mu : ℝ) (sig : BusemannSign) (I : VelocityInterval) (C d : ℝ)
    (hd : 0 < d)
    (hgap : velocityIntervalRate mu I + d ≤
      velocityIntervalRate mu ⟨(⊥, ⊤), by simp⟩)
    (hshape : ∀ (J : VelocityInterval) (eps : ℝ), 0 < eps →
      ∃ R : Set.Iio (0 : ℝ), ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
        ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
          ∃ mass : Set.Ioi (0 : ℝ),
            is_busemann_velocity_integral z b mu sig J r t x mass ∧
            Real.log mass.1 ≤ eps * |r.1| + (|mu| + 4) * |x| +
              |r.1| * velocityIntervalRate mu J ∧
            -eps * |r.1| - (|mu| + 4) * |x| +
              |r.1| * velocityIntervalRate mu J ≤ Real.log mass.1) :
    ∃ R : Set.Iio (0 : ℝ), ∀ r : Set.Iio (0 : ℝ), r.1 ≤ R.1 →
      ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C, ∀ hrt : r.1 < t,
        IntegrableOn (busemannVelocityIntegrand z b mu sig r.1 t x hrt)
          (velocitySourceInterval I r) ∧
        Integrable (busemannVelocityIntegrand z b mu sig r.1 t x hrt) ∧
        (∫ w in velocitySourceInterval I r,
          busemannVelocityIntegrand z b mu sig r.1 t x hrt w) ≤
          Real.exp (-(d / 2) * |r.1|) *
            ∫ w, busemannVelocityIntegrand z b mu sig r.1 t x hrt w := by
  -- Compare each exterior integral with the full recovery integral.
  let J : VelocityInterval := ⟨(⊥, ⊤), by simp⟩
  obtain ⟨R₁, h₁⟩ := hshape I (d / 8) (by positivity)
  obtain ⟨R₂, h₂⟩ := hshape J (d / 8) (by positivity)
  let K : ℝ := (2 * (|mu| + 4) * C) / (d / 4)
  let R : Set.Iio (0 : ℝ) := ⟨min (min R₁.1 R₂.1) (-K),
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) R₁.2⟩
  refine ⟨R, ?_⟩
  intro r hr t ht x hx hrt
  have hr₁ : r.1 ≤ R₁.1 := hr.trans (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr₂ : r.1 ≤ R₂.1 := hr.trans (le_trans (min_le_left _ _) (min_le_right _ _))
  obtain ⟨m₁, ⟨_, hi₁, hm₁⟩, hu, _⟩ := h₁ r hr₁ t ht x hx
  obtain ⟨m₂, ⟨_, hi₂, hm₂⟩, _, hl⟩ := h₂ r hr₂ t ht x hx
  have hJ : velocitySourceInterval J r = Set.univ := by
    ext w
    simp [velocitySourceInterval, velocityInterval, J]
  rw [hJ, Measure.restrict_univ] at hm₂
  rw [hJ, integrableOn_univ] at hi₂
  refine ⟨hi₁, hi₂, ?_⟩
  -- The gap absorbs the compact terminal error uniformly.
  have ha : K ≤ |r.1| := by
    have h := hr.trans (min_le_right (min R₁.1 R₂.1) (-K))
    rw [abs_of_neg r.2]
    linarith
  have hK : (d / 4) * K = 2 * (|mu| + 4) * C := by
    dsimp [K]
    field_simp
  have hxbound : (|mu| + 4) * |x| ≤ (|mu| + 4) * C :=
    mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by positivity)
  have hscale := mul_le_mul_of_nonneg_left ha (show 0 ≤ d / 4 by positivity)
  have hgap' := mul_le_mul_of_nonneg_left hgap (abs_nonneg r.1)
  have hlog : Real.log m₁.1 ≤ -(d / 2) * |r.1| + Real.log m₂.1 := by
    dsimp [J] at hgap' hl
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log m₁.2, Real.exp_log m₂.2] at hexp
  simpa only [← hm₁, ← hm₂] using hexp


private theorem backward_polymer_exterior_bound
    (z : PositiveGreenFunction) (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (r : Set.Iio (0 : ℝ)) (t y : ℝ) (hrt : r.1 < t)
    (Q : BackwardPolymerLaw t) (hQ : is_backward_polymer z.1 b lam sig t y Q)
    (I : VelocityInterval) (a : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hsub : S ⊆ velocitySourceInterval I r)
    (hadd : ∀ p q v : ℝ × ℝ, b lam sig (p,q) + b lam sig (q,v) = b lam sig (p,v))
    (hrec : Real.exp (b lam sig ((r,0),(t,y))) =
      ∫ w, busemannVelocityIntegrand z.1 b lam sig r.1 t y hrt w)
    (hi : Integrable (busemannVelocityIntegrand z.1 b lam sig r.1 t y hrt))
    (hbound : (∫ w in velocitySourceInterval I r,
      busemannVelocityIntegrand z.1 b lam sig r.1 t y hrt w) ≤
        Real.exp (-a * |r.1|) *
          ∫ w, busemannVelocityIntegrand z.1 b lam sig r.1 t y hrt w) :
    Q.toMeasure {X | X ⟨r.1, hrt.le⟩ ∈ S} ≤ ENNReal.ofReal (Real.exp (-a * |r.1|)) := by
  -- Additivity factors the one-time density through the anchored integrand.
  let f := busemannVelocityIntegrand z.1 b lam sig r.1 t y hrt
  let k := Real.exp (b lam sig ((t,y),(r,0)))
  have hfpos (w : ℝ) : 0 ≤ f w :=
    (busemannVelocityIntegrand_pos z b lam sig r.1 t y w hrt).le
  have hk : 0 ≤ k := (Real.exp_pos _).le
  have hfactor : ∀ w, backwardPolymerDensity z.1 b lam sig r.1 t hrt w y = k * f w := by
    intro w
    have h := hadd (t,y) (r.1,0) (r.1,w)
    dsimp [backwardPolymerDensity, signedRecoveryIntegrand, f,
      busemannVelocityIntegrand, greenSlab, k]
    rw [← h, Real.exp_add]
    ring
  -- Recovery and the zero diagonal normalize the common factor.
  have hnorm : k * (∫ w, f w) = 1 := by
    rw [← hrec]
    dsimp [k]
    rw [← Real.exp_add]
    have h := hadd (t,y) (r.1,0) (t,y)
    have hz := hadd (t,y) (t,y) (t,y)
    have : b lam sig ((t,y),(t,y)) = 0 := by linarith
    rw [h, this, Real.exp_zero]
  have hmono : (∫ w in S, f w) ≤ ∫ w in velocitySourceInterval I r, f w :=
    setIntegral_mono_set hi.integrableOn (Filter.Eventually.of_forall hfpos)
      (Filter.Eventually.of_forall hsub)
  have hreal : k * (∫ w in S, f w) ≤ Real.exp (-a * |r.1|) := by
    have hm := mul_le_mul_of_nonneg_left (hmono.trans hbound) hk
    nlinarith [hnorm, Real.exp_pos (-a * |r.1|)]
  have hden : IntegrableOn (fun w => backwardPolymerDensity z.1 b lam sig r.1 t hrt w y) S := by
    have heq : (fun w => backwardPolymerDensity z.1 b lam sig r.1 t hrt w y) =
        fun w => k * f w := funext hfactor
    rw [heq]
    exact (hi.const_mul k).integrableOn
  -- The one-time law turns the integral estimate into a probability bound.
  have hmeasure := backward_polymer_one_time_marginal z.1 b lam sig r.1 t y hrt Q hQ
  have hmeasure := congrArg (fun m : Measure ℝ => m S) hmeasure
  rw [Measure.map_apply (ContinuousMap.measurable_eval _) hS,
    withDensity_apply _ hS] at hmeasure
  change Q.toMeasure {X | X ⟨r.1, hrt.le⟩ ∈ S} = _ at hmeasure
  rw [hmeasure, ← ofReal_integral_eq_lintegral_ofReal hden
    (Filter.Eventually.of_forall (fun w => by
      change 0 ≤ backwardPolymerDensity z.1 b lam sig r.1 t hrt w y
      rw [hfactor]
      exact mul_nonneg hk (hfpos w)))]
  have heq : (∫ w in S, backwardPolymerDensity z.1 b lam sig r.1 t hrt w y) =
      k * ∫ w in S, f w := by
    simp_rw [hfactor]
    rw [integral_const_mul]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hreal


/-- The characteristic-cone complement is exponentially small uniformly over
terminal compacts, as used in `Q-LDP` and `hyp67`. -/
theorem backward_polymer_uniform_cone_tail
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
      ∀ (lam : ℝ) (sig : BusemannSign) (C δ : ℝ), 0 < C → 0 < δ →
        ∃ c R : ℝ, 0 < c ∧ R < -C ∧
          ∀ r : ℝ, r ≤ R → ∀ t ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
            ∀ (hrt : r ≤ t) (Q : BackwardPolymerLaw t),
              is_backward_polymer (Z ω) (B ω) lam sig t y Q →
                Q.toMeasure {X | δ ≤ |X ⟨r, hrt⟩ / r + lam|} ≤
                  ENNReal.ofReal (Real.exp (-c * |r|)) := by
  classical
  -- Intersect the simultaneous shape, additivity, recovery, and positivity events.
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨E, hEm, hEone, hrec⟩ := original_busemann_signed_recovery_event P.1 W hW Z hZ B hB
  have hE : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
    exact (mem_ae_iff_prob_eq_one hEm).2 hEone
  have hpos : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact cgh_green_positive_ae P.1 W hW Z hZ
  filter_upwards [original_busemann_integral_shape ι P W hW hrecall Z hZ B hB,
    original_noise_busemann_additivity P.1 W Z B hB, hE, hpos] with ω hshape hadd hω hz
  intro lam sig C δ hC hδ
  -- Apply the two strict quadratic gaps with a shared terminal cutoff.
  let I₁ : VelocityInterval := ⟨(⊥, (lam - δ / 2 : ℝ)), EReal.bot_lt_coe _⟩
  let I₂ : VelocityInterval := ⟨((lam + δ / 2 : ℝ), ⊤), EReal.coe_lt_top _⟩
  let d := δ ^ 2 / 8
  have hd : 0 < d := by dsimp [d]; positivity
  have hgaps := velocityIntervalRate_flank_gaps lam lam δ hδ
  obtain ⟨R₁, h₁⟩ := exterior_mass_exponential (Z ω) (B ω) lam sig I₁ C d hd
    hgaps.1 (fun J eps heps => hshape lam sig J C hC eps heps)
  obtain ⟨R₂, h₂⟩ := exterior_mass_exponential (Z ω) (B ω) lam sig I₂ C d hd
    hgaps.2 (fun J eps heps => hshape lam sig J C hC eps heps)
  let c : ℝ := d / 4
  have hc : 0 < c := by dsimp [c]; positivity
  let K : ℝ := Real.log 2 / c
  let R : ℝ := min (min R₁.1 R₂.1) (min (-C - 1) (-K))
  have hRC : R < -C := by dsimp [R]; have := min_le_right (min R₁.1 R₂.1) (min (-C - 1) (-K)); have := min_le_left (-C - 1) (-K); linarith
  refine ⟨c, R, hc, hRC, ?_⟩
  intro r hr t ht y hy hrt Q hQ
  have hr0 : r < 0 := by linarith
  have hrt' : r < t := by linarith [ht.1]
  let rn : Set.Iio (0 : ℝ) := ⟨r, hr0⟩
  have hr₁ : rn.1 ≤ R₁.1 := hr.trans (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr₂ : rn.1 ≤ R₂.1 := hr.trans (le_trans (min_le_left _ _) (min_le_right _ _))
  obtain ⟨_, hi, hb₁⟩ := h₁ rn hr₁ t ht y hy hrt'
  obtain ⟨_, _, hb₂⟩ := h₂ rn hr₂ t ht y hy hrt'
  -- Cover the cone complement by closed half-lines inside the exterior intervals.
  let S₁ : Set ℝ := {w | w / |r| ≤ lam - δ}
  let S₂ : Set ℝ := {w | lam + δ ≤ w / |r|}
  have hS₁ : MeasurableSet S₁ := measurableSet_le (measurable_id.div_const _) measurable_const
  have hS₂ : MeasurableSet S₂ := measurableSet_le measurable_const (measurable_id.div_const _)
  have hs₁ : S₁ ⊆ velocitySourceInterval I₁ rn := by
    intro w hw
    change (⊥ : EReal) < ((w / |r| : ℝ) : EReal) ∧ ((w / |r| : ℝ) : EReal) < (lam - δ / 2 : ℝ)
    exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by dsimp [S₁] at hw; linarith)⟩
  have hs₂ : S₂ ⊆ velocitySourceInterval I₂ rn := by
    intro w hw
    change ((lam + δ / 2 : ℝ) : EReal) < ((w / |r| : ℝ) : EReal) ∧ ((w / |r| : ℝ) : EReal) < ⊤
    exact ⟨EReal.coe_lt_coe_iff.mpr (by dsimp [S₂] at hw; linarith), EReal.coe_lt_top _⟩
  have ha : ∀ p q v : ℝ × ℝ, B ω lam sig (p,q) + B ω lam sig (q,v) = B ω lam sig (p,v) := by
    rintro ⟨a,b⟩ ⟨e,f⟩ ⟨g,h⟩
    exact hadd lam sig a b e f g h
  have hre := (hrec ω hω r t r 0 y lam sig hrt').2.2
  change Real.exp (B ω lam sig ((r,0),(t,y))) =
    ∫ w, busemannVelocityIntegrand (Z ω) (B ω) lam sig r t y hrt' w at hre
  have hp₁ := backward_polymer_exterior_bound ⟨Z ω, hz⟩ (B ω) lam sig rn t y hrt' Q hQ I₁ (d / 2) S₁ hS₁ hs₁ ha hre hi hb₁
  have hp₂ := backward_polymer_exterior_bound ⟨Z ω, hz⟩ (B ω) lam sig rn t y hrt' Q hQ I₂ (d / 2) S₂ hS₂ hs₂ ha hre hi hb₂
  have hsub : {X : BackwardPolymerPath t | δ ≤ |X ⟨r, hrt⟩ / r + lam|} ⊆
      {X | X ⟨r, hrt'.le⟩ ∈ S₁} ∪ {X | X ⟨r, hrt'.le⟩ ∈ S₂} := by
    intro X hX
    have heq : X ⟨r, hrt⟩ / r + lam = -(X ⟨r, hrt'.le⟩ / |r| - lam) := by
      rw [abs_of_neg hr0, div_neg]
      ring
    change δ ≤ |X ⟨r, hrt⟩ / r + lam| at hX
    rw [heq, abs_neg] at hX
    rcases (le_abs.mp hX) with h | h
    · right; dsimp [S₂]; linarith
    · left; dsimp [S₁]; linarith
  -- Absorb the two exterior probabilities into one exponential.
  have hK : K ≤ |r| := by
    have hh : r ≤ -K := hr.trans (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [abs_of_neg hr0]
    linarith
  have hscale : Real.log 2 ≤ c * |r| := by
    have hh := mul_le_mul_of_nonneg_left hK hc.le
    have hk : c * K = Real.log 2 := by dsimp [K]; field_simp
    linarith
  have hexp : 2 * Real.exp (-(d / 2) * |r|) ≤ Real.exp (-c * |r|) := by
    have hh := Real.exp_le_exp.mpr (show Real.log 2 + (-(d / 2) * |r|) ≤ -c * |r| by
      dsimp [c] at *; nlinarith)
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hh
    exact hh
  calc
    Q.toMeasure _ ≤ Q.toMeasure ({X | X ⟨r, hrt'.le⟩ ∈ S₁} ∪ {X | X ⟨r, hrt'.le⟩ ∈ S₂}) := measure_mono hsub
    _ ≤ Q.toMeasure {X | X ⟨r, hrt'.le⟩ ∈ S₁} + Q.toMeasure {X | X ⟨r, hrt'.le⟩ ∈ S₂} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(d / 2) * |r|)) + ENNReal.ofReal (Real.exp (-(d / 2) * |r|)) := add_le_add hp₁ hp₂
    _ = ENNReal.ofReal (2 * Real.exp (-(d / 2) * |r|)) := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num; ring
    _ ≤ ENNReal.ofReal (Real.exp (-c * |r|)) := ENNReal.ofReal_le_ofReal hexp


end KPZErgodicity
end
