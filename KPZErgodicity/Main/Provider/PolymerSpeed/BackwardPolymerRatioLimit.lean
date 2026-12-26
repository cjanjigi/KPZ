module

public import KPZErgodicity.Main.Provider.PolymerSpeed.BackwardPolymerRatioLimitAux
public import KPZErgodicity.Frozen.Main.PolymerSpeed.IsPolymerRatioLimit
public import KPZErgodicity.Main.BackwardPolymer.WindowConsistency
public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofs
public import KPZErgodicity.Main.Busemann.GreenRealLimit
public import KPZErgodicity.Main.Provider.BackwardPolymer.BackwardPolymerWindowCharacterization
public import KPZErgodicity.Main.PolymerSpeed.ReverseRatioConvergence

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixC
open scoped Topology ENNReal NNReal

private theorem continuous_green_start (z : GreensCDRP.NormalizedGreenFunction)
    {d s : ℝ} (hds : d < s) (x : ℝ) :
    Continuous (fun w => green z d w s x hds) :=
  (GreensCDRP.sheGreen z 1).continuous.comp
    (show Continuous (fun w : ℝ =>
      (⟨(d, w, s, x), hds⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples)) from
      Continuous.subtype_mk (by fun_prop) _)

private theorem integrable_anchor_ratio
    {z : GreensCDRP.NormalizedGreenFunction} {b : SignedCocycle} {lam : ℝ}
    {sig : BusemannSign} {d s t x y : ℝ} (hds : d < s) (hst : s ≤ t)
    (Q : BackwardPolymerLaw t)
    (hwin : is_icm_dirac_polymer z d t (hds.trans_le hst)
      (backwardPolymerBoundaryMeasure b lam sig d) y (backwardPolymerWindowLaw d t Q))
    (hpos : ∀ w, 0 < green z d w s x hds ∧ 0 < green z d w t y (hds.trans_le hst))
    (hrec : Integrable (fun w => green z d w s x hds * Real.exp (b lam sig ((d, 0), (d, w)))))
    (hinitial : ∀ (f : ↥GreensCDRP.icm) (M : GreensCDRP.PathLaw d t),
      is_icm_dirac_polymer z d t (hds.trans_le hst) f.1 y M →
      ∃ hden, M.toMeasure.map (fun X => X ⟨d, le_rfl, (hds.trans_le hst).le⟩) =
          piRfKernel z d d t le_rfl (hds.trans_le hst) f y hden ∧
        piRfKernel z d d t le_rfl (hds.trans_le hst) f y hden =
          f.1.withDensity (fun w => ENNReal.ofReal
            (piRfBoundaryDensity z d t (hds.trans_le hst) f w y hden))) :
    Integrable (fun X : BackwardPolymerPath t =>
      green z d (X ⟨d, hds.le.trans hst⟩) s x hds /
        green z d (X ⟨d, hds.le.trans hst⟩) t y (hds.trans_le hst)) Q.toMeasure := by
  let hdt := hds.trans_le hst
  let f : ↥GreensCDRP.icm := ⟨_, hwin.1⟩
  obtain ⟨hden, hmap, hdensity⟩ := hinitial f _ hwin
  let R := fun w => green z d w s x hds / green z d w t y hdt
  have hR : Measurable R := ((continuous_green_start z hds x).div
    (continuous_green_start z hdt y) fun w => (hpos w).2.ne').measurable
  let eval := fun X : BackwardPolymerPath t => X ⟨d, hdt.le⟩
  have heval : Measurable eval := ContinuousMap.measurable_eval _
  have hrestrict : Measurable (backwardPolymerWindow d t) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval (⟨u.1, u.2.2⟩ : Set.Iic t)
  -- Move the anchor evaluation through the very window supplied by WINDOW.
  rw [backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (ContinuousMap.measurable_eval _) hrestrict] at hmap
  change Q.toMeasure.map eval = _ at hmap
  change Integrable (R ∘ eval) _
  rw [← integrable_map_measure hR.aestronglyMeasurable heval.aemeasurable, hmap, hdensity]
  let D := (GreensCDRP.superposition z 1 d t y hdt f.1).toReal
  have hD : 0 < D := ENNReal.toReal_pos hden.2.1.ne' hden.2.2.ne
  let A := fun w : ℝ => Real.exp (b lam sig ((d, 0), (d, w)))
  let G := fun w => green z d w t y hdt / D
  have hA : Measurable A := ((b lam sig).continuous.measurable.comp (by fun_prop)).exp
  have hG : Measurable G := (continuous_green_start z hdt y).measurable.div_const D
  -- Cancel the terminal Green factor and retain the constant window normalizer.
  change Integrable R ((volume.withDensity (fun w => ENNReal.ofReal (A w))).withDensity
    (fun w => ENNReal.ofReal (G w)))
  refine ⟨hR.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => (div_pos (hpos w).1 (hpos w).2).le),
    lintegral_withDensity_eq_lintegral_mul _ hG.ennreal_ofReal hR.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hA.ennreal_ofReal
      (hG.ennreal_ofReal.mul hR.ennreal_ofReal)]
  have heq (w : ℝ) : ENNReal.ofReal (A w) * (ENNReal.ofReal (G w) * ENNReal.ofReal (R w)) =
      ENNReal.ofReal (green z d w s x hds * A w / D) := by
    rw [← ENNReal.ofReal_mul (div_pos (hpos w).2 hD).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    dsimp only [G, R]
    field_simp [(hpos w).2.ne', hD.ne']
    exact mul_comm _ _
  simp only [Pi.mul_apply, heq]
  exact
    (hasFiniteIntegral_iff_ofReal (ae_of_all (volume : Measure ℝ) fun w =>
      (div_pos (mul_pos (hpos w).1 (Real.exp_pos _)) hD).le)).mp (hrec.div_const D).2

set_option linter.unusedVariables false in
/-- The signed backward-polymer ratio limit in `eq:polyMG`.
Assumes `backward_polymer_window_characterization_provider` from
KM-PROVE-MAIN-WINDOW and `tendsto_reverse_condExp_real_of_continuous`
from KM-PROVE-MAIN-REVERSE-CE. -/
theorem backward_polymer_ratio_limit_provider_of_deps
    (h_backward_polymer_window_characterization_provider : ∀
      (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (hW : GreensCDRP.IsWhiteNoise P.1 W)
      (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (hB : is_original_noise_busemann P.1 W Z B),
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        ∀ (lam : ℝ) (sig : BusemannSign) (r t y : ℝ) (hrt : r < t),
          (∃! M : GreensCDRP.PathLaw r t,
            is_icm_dirac_polymer (Z ω) r t hrt
              (backwardPolymerBoundaryMeasure (B ω) lam sig r) y M) ∧
          ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
            is_icm_dirac_polymer (Z ω) r t hrt
              (backwardPolymerBoundaryMeasure (B ω) lam sig r) y
              (backwardPolymerWindowLaw r t Q))
    (h_tendsto_reverse_condExp_real_of_continuous : ∀
      {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T : ℝ) (ℱ : Set.Iic T → MeasurableSpace Ω)
      (hmono : Monotone ℱ) (hle : ∀ r, ℱ r ≤ mΩ)
      (Y : Ω → ℝ) (hY : Integrable Y μ)
      (M : Set.Iic T → Ω → ℝ)
      (hM : ∀ r, M r =ᵐ[μ] μ[Y | ℱ r])
      (hc : ∀ᵐ ω ∂μ, Continuous (fun r => M r ω)),
      ∃ L : Ω → ℝ, Integrable L μ ∧
        (∀ᵐ ω ∂μ, Tendsto (fun r => M r ω)
          (Filter.comap (fun r : Set.Iic T => r.1) atBot) (𝓝 (L ω))) ∧
        (∀ r, Integrable (fun ω => |M r ω - L ω|) μ) ∧
        Tendsto (fun r => ∫ ω, |M r ω - L ω| ∂μ)
          (Filter.comap (fun r : Set.Iic T => r.1) atBot) (𝓝 0))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (t y lam : ℝ) (sig : BusemannSign) (s x : ℝ), s ≤ t →
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          ∀ᵐ X ∂Q.toMeasure, ∃ value : ℝ,
            is_polymer_ratio_limit (Z ω) t y s x X value := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨Ew, hEwm, hEw1, hEw⟩ :=
    h_backward_polymer_window_characterization_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨Er, hErm, hEr1, hEr⟩ := backwardPolymer_boundary_recovery ι P W hW hrecall Z hZ B hB
  have hgreen := GreensCDRP.isRnField_ae_positive _ P.1 W hW Z hZ
  have hck := green_chapman_kolmogorov_ae _ P.1 W hW Z hZ
  have hinit := icm_dirac_polymer_initial_marginal_ae_provider P.1 W hW Z hZ
  have htel := backwardPolymer_meshDensity_telescope_ae P.1 W Z B hB
  -- Intersect completed events before choosing any slopes, endpoints or paths.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let Pc := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure Pc := ⟨measure_univ (μ := P.1)⟩
  have hw : ∀ᵐ ω ∂Pc, ω ∈ Ew := (mem_ae_iff_prob_eq_one hEwm).2 hEw1
  have hr : ∀ᵐ ω ∂Pc, ω ∈ Er := (mem_ae_iff_prob_eq_one hErm).2 hEr1
  have hgood := hw.and (hr.and (hgreen.and (hck.and (hinit.and htel))))
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hNzero, ?_⟩
  intro ω hω t y lam sig s x hst Q hQ
  obtain ⟨hωw, hωr, hp, hCK, hInitial, hTele⟩ :=
    not_not.mp (fun hbad => hω (hNsub hbad))
  let z := Z ω
  have hpos (a u v w : ℝ) (hav : a < v) : 0 < green z a u v w hav :=
    GreensCDRP.segment_green_pos z 1 a u v w hav (hp a u v w 1 hav.le)
  let d := s - 1
  have hds : d < s := sub_lt_self _ zero_lt_one
  have hdt := hds.trans_le hst
  let d₀ : Set.Iic d := ⟨d, le_rfl⟩
  let ℱ := fun r : Set.Iic d => genericPolymerPast t r.1 (r.2.trans hdt.le)
  let M := fun (r : Set.Iic d) (X : BackwardPolymerPath t) =>
    green z r.1 (X ⟨r.1, r.2.trans hdt.le⟩) s x (r.2.trans_lt hds) /
      green z r.1 (X ⟨r.1, r.2.trans hdt.le⟩) t y (r.2.trans_lt hdt)
  -- WINDOW and recovery give an integrable ratio at the one fixed later cut.
  have hY : Integrable (M d₀) Q.toMeasure :=
    integrable_anchor_ratio hds hst Q ((hEw ω hωw lam sig d t y hdt).2 Q hQ)
      (fun w => ⟨hpos d w s x hds, hpos d w t y hdt⟩) (hEr ω hωr lam sig d s x hds).1
      (fun f L hL => by
        obtain ⟨hden, hm, hd, _, _⟩ := hInitial d t hdt f y L hL
        exact ⟨hden, hm, hd⟩)
  -- The earlier-past fields are nested and each ratio is measurable in its own field.
  have hmono : Monotone ℱ := by
    intro a b hab
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (v : Set.Iic b.1 → ℝ) (r : Set.Iic a.1) => v ⟨r.1, r.2.trans hab⟩)
    · exact Measurable.of_eval fun _ => measurable_pi_apply _
    · rfl
  have hle (r : Set.Iic d) : ℱ r ≤ (inferInstance : MeasurableSpace (BackwardPolymerPath t)) :=
    (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _).comap_le
  have hm (r : Set.Iic d) : Measurable[ℱ r] (M r) := by
    have he : Measurable[ℱ r] (fun X : BackwardPolymerPath t => X ⟨r.1, r.2.trans hdt.le⟩) :=
      (measurable_pi_apply (⟨r.1, le_rfl⟩ : Set.Iic r.1)).comp
        (comap_measurable (fun (X : BackwardPolymerPath t) (u : Set.Iic r.1) =>
          X ⟨u.1, u.2.trans (r.2.trans hdt.le)⟩))
    exact ((continuous_green_start z (r.2.trans_lt hds) x).measurable.comp he).div
      ((continuous_green_start z (r.2.trans_lt hdt) y).measurable.comp he)
  -- Use the cylinder identity with both tests on this same law Q.
  have hM (r : Set.Iic d) : M r =ᵐ[Q.toMeasure] Q.toMeasure[M d₀ | ℱ r] := by
    obtain hlt | heq := r.2.lt_or_eq
    · exact (backwardPolymer_greenRatio_condExp hQ hpos (hTele lam sig t y)
        hlt hds hst x (fun v => hCK r.1 v d s x hlt hds) hY).2
    · have hr : r = d₀ := Subtype.ext heq
      subst r
      rw [condExp_of_stronglyMeasurable (hle d₀) (hm d₀).stronglyMeasurable hY]
  -- Strict time gaps and path continuity give the continuous conditional-expectation version.
  have hc (X : BackwardPolymerPath t) : Continuous (fun r => M r X) := by
    have hX : Continuous (fun r : Set.Iic d => X ⟨r.1, r.2.trans hdt.le⟩) :=
      X.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hG (u v : ℝ) (hdu : d < u) :
        Continuous (fun r : Set.Iic d =>
          green z r.1 (X ⟨r.1, r.2.trans hdt.le⟩) u v (r.2.trans_lt hdu)) :=
      (GreensCDRP.sheGreen z 1).continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.prodMk
          (hX.prodMk (continuous_const.prodMk continuous_const))) (fun r => r.2.trans_lt hdu))
    exact (hG s x hds).div (hG t y hdt) fun r => (hpos r.1 _ t y _).ne'
  -- Lift the path space to the universe of the supplied reverse-expectation theorem.
  let e : BackwardPolymerPath t ≃ᵐ ULift (BackwardPolymerPath t) := MeasurableEquiv.ulift.symm
  let μ := Q.toMeasure.map e
  have hmap : MeasurePreserving e Q.toMeasure μ := ⟨e.measurable, rfl⟩
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  let ℱ' := fun r => (ℱ r).comap e.symm
  let M' := fun r => M r ∘ e.symm
  have hmono' : Monotone ℱ' := fun _ _ hab => MeasurableSpace.comap_mono (hmono hab)
  have hle' (r : Set.Iic d) :
      ℱ' r ≤ (inferInstance : MeasurableSpace (ULift (BackwardPolymerPath t))) :=
    (MeasurableSpace.comap_mono (hle r)).trans e.symm.measurable.comap_le
  have hm' (r : Set.Iic d) : Measurable[ℱ' r] (M' r) :=
    (hm r).comp (comap_measurable _)
  have hi' (r : Set.Iic d) : Integrable (M' r) μ :=
    (hmap.integrable_comp_emb e.measurableEmbedding).mp
      (show Integrable (M' r ∘ e) Q.toMeasure by
        simpa only [Function.comp_def, M', MeasurableEquiv.symm_apply_apply] using
          integrable_condExp.congr (hM r).symm)
  -- Transport the conditional expectations by their set-integral characterization.
  have hM' (r : Set.Iic d) : M' r =ᵐ[μ] μ[M' d₀ | ℱ' r] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (hle' r) (hi' d₀)
      (fun _ _ _ => (hi' r).integrableOn) ?_ (hm' r).aestronglyMeasurable
    intro A hA _
    obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    simp only [μ, setIntegral_map_equiv, Set.preimage_preimage, Function.comp_def, M',
      MeasurableEquiv.symm_apply_apply]
    change (∫ X in S, M r X ∂Q.toMeasure) = ∫ X in S, M d₀ X ∂Q.toMeasure
    rw [setIntegral_congr_ae (hle r S hS) ((hM r).mono fun _ h _ => h),
      setIntegral_condExp (hle r) hY hS]
  obtain ⟨L, _, hlim, _, _⟩ := h_tendsto_reverse_condExp_real_of_continuous
    μ d ℱ' hmono' hle' (M' d₀) (hi' d₀) M' hM' (ae_of_all μ fun X => hc (e.symm X))
  -- Pull the pathwise limit back to Q and restrict to the frozen ratio-time filter.
  filter_upwards [hmap.quasiMeasurePreserving.ae hlim] with X hX
  refine ⟨L (e X), ?_⟩
  intro ε hε
  have hX' : Tendsto (fun r => M r X) (comap (fun r : Set.Iic d => r.1) atBot)
      (𝓝 (L (e X))) := by
    simpa only [M', Function.comp_apply, MeasurableEquiv.symm_apply_apply] using hX
  have hev := Metric.tendsto_nhds.1 hX' ε hε
  apply eventually_comap.mpr
  filter_upwards [eventually_comap.mp hev, eventually_le_atBot d] with a ha had r hra
  let q : Set.Iic d := ⟨r.1, hra ▸ had⟩
  have hqs := q.2.trans_lt hds
  have hqt := q.2.trans_lt hdt
  refine ⟨_, ⟨hqt, hqs, hpos _ _ _ _ hqt, rfl⟩, ?_⟩
  simpa only [Real.dist_eq, M] using ha q hra

/-- Provider for `eq:polyMG`, using the merged backward-window and reverse conditional-expectation results. -/
theorem backward_polymer_ratio_limit_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (t y lam : ℝ) (sig : BusemannSign) (s x : ℝ), s ≤ t →
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          ∀ᵐ X ∂Q.toMeasure, ∃ value : ℝ,
            is_polymer_ratio_limit (Z ω) t y s x X value := by
  exact backward_polymer_ratio_limit_provider_of_deps.{0}
    backward_polymer_window_characterization_provider
    tendsto_reverse_condExp_real_of_continuous ι P W hW hrecall Z hZ B hB

end KPZErgodicity

end
