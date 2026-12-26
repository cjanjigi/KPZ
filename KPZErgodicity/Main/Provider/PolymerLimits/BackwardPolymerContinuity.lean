module

public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerBoundaryMeasure
public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Frozen.Main.PolymerLimits.BackwardPolymerRootLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.SignedPolymerWindowLimit
public import KPZErgodicity.Main.Provider.BackwardPolymer.BackwardPolymerWindowCharacterization
public import KPZErgodicity.Main.GreenReconstruction.BusemannPathEvent
public import GreensCDRP.Polymer.Provider.M2MDiracContinuity
public import GreensCDRP.Polymer.Provider.M2MExistsUnique
public import GreensCDRP.Setting.Provider.ICMMDirac
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Convergence.WholeLineProducts
public import PathLaws.Measure.CommonKernelVariation

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

private theorem probabilityMeasure_map_map
    {A D F : Type*} [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace F]
    (P : ProbabilityMeasure A) {f : A → D} {g : D → F}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

/-- The compact exhaustion supplies the omitted passage from convergence on each
finite past window to weak convergence on the past half-line in `sem-pol.b`.
It uses `PathLaws.WholeLine.tendsto_of_window_restrictions_provider`. -/
private theorem tendsto_backwardPolymerLaw_of_window_limits {t : ℝ}
    (Q : ℕ → BackwardPolymerLaw t) (P : BackwardPolymerLaw t)
    (h : ∀ m : ℕ, Tendsto (fun n => backwardPolymerWindowLaw (t - (m + 1 : ℕ)) t (Q n))
      atTop (𝓝 (backwardPolymerWindowLaw (t - (m + 1 : ℕ)) t P))) :
    Tendsto Q atTop (𝓝 P) := by
  -- Move the terminal time to zero and extend paths constantly beyond it.
  let clamp : C(ℝ, Iic t) :=
    ⟨fun x => ⟨min (t + x) t, min_le_right _ _⟩, by fun_prop⟩
  let extend : BackwardPolymerPath t → C(ℝ, ℝ) := fun X => X.comp clamp
  let retract : C(ℝ, ℝ) → BackwardPolymerPath t := fun X =>
    X.comp ⟨fun u => (u : ℝ) - t, by fun_prop⟩
  have he : Continuous extend := ContinuousMap.continuous_precomp clamp
  have hr : Continuous retract := ContinuousMap.continuous_precomp _
  have hretract : retract ∘ extend = id := by
    funext X
    ext r
    change X ⟨min (t + ((r : ℝ) - t)) t, _⟩ = X r
    congr 1
    apply Subtype.ext
    change min (t + ((r : ℝ) - t)) t = (r : ℝ)
    rw [show t + ((r : ℝ) - t) = r by ring, min_eq_left r.2]
  -- A symmetric window of the extension factors through one past window.
  have hw (m : ℕ) : Tendsto (fun n => ((Q n).map extend).map (PathLaws.WholeLine.restrictToWindow m))
      atTop (𝓝 ((P.map extend).map (PathLaws.WholeLine.restrictToWindow m))) := by
    let j : C(Icc (-(m : ℝ)) (m : ℝ), Icc (t - (m + 1 : ℕ)) t) :=
      ⟨fun r => ⟨min (t + r) t, le_min (by push_cast; linarith [r.2.1])
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]), min_le_right _ _⟩, by fun_prop⟩
    let e : GreensCDRP.Path (t - (m + 1 : ℕ)) t → C(Icc (-(m : ℝ)) (m : ℝ), ℝ) :=
      fun X => X.comp j
    have hc : Continuous e := ContinuousMap.continuous_precomp j
    have hrestrict : Continuous (backwardPolymerWindow (t - (m + 1 : ℕ)) t) :=
      ContinuousMap.continuous_precomp _
    have hmap (M : BackwardPolymerLaw t) :
        (M.map extend).map (PathLaws.WholeLine.restrictToWindow m) =
          (backwardPolymerWindowLaw (t - (m + 1 : ℕ)) t M).map e := by
      rw [backwardPolymerWindowLaw,
        probabilityMeasure_map_map M he.measurable
          (PathLaws.WholeLine.continuous_restrictToWindow_provider m).measurable,
        probabilityMeasure_map_map M hrestrict.measurable hc.measurable]
      rfl
    simpa only [Function.comp_def, hmap] using (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp (h m)
  -- Exhaustion gives convergence of extensions, and the continuous retraction recovers the laws.
  have hfull := PathLaws.WholeLine.tendsto_of_window_restrictions_provider
    (fun n => (Q n).map extend) (P.map extend) hw
  have hmap (M : BackwardPolymerLaw t) : (M.map extend).map retract = M := by
    rw [probabilityMeasure_map_map M he.measurable hr.measurable, hretract]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  simpa only [Function.comp_def, hmap] using
    (ProbabilityMeasure.continuous_map hr).continuousAt.tendsto.comp hfull

private theorem density_le_flanks {b : SignedCocycle}
    (hord : ∀ t x y mu lam : ℝ, x < y → mu < lam →
      b mu .minus ((t,x),(t,y)) ≤ b mu .plus ((t,x),(t,y)) ∧
      b mu .plus ((t,x),(t,y)) ≤ b lam .minus ((t,x),(t,y)) ∧
      b lam .minus ((t,x),(t,y)) ≤ b lam .plus ((t,x),(t,y)) ∧
      b mu .plus ((t,y),(t,x)) ≤ b mu .minus ((t,y),(t,x)) ∧
      b lam .minus ((t,y),(t,x)) ≤ b mu .plus ((t,y),(t,x)) ∧
      b lam .plus ((t,y),(t,x)) ≤ b lam .minus ((t,y),(t,x)))
    (hdiag : ∀ (l : ℝ) (sig : BusemannSign) (r : ℝ), b l sig ((r, 0), (r, 0)) = 0)
    (r a mu d w : ℝ) (ham : a < mu) (hmd : mu < d) (sig : BusemannSign) :
    Real.exp (b mu sig ((r, 0), (r, w))) ≤
      Real.exp (b a .minus ((r, 0), (r, w))) + Real.exp (b d .plus ((r, 0), (r, w))) := by
  -- At positive positions use the upper slope and at negative positions the lower slope.
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have h := hord r w 0 a mu hw ham
    have hb : b mu sig ((r, 0), (r, w)) ≤ b a .minus ((r, 0), (r, w)) := by
      cases sig with
      | minus => exact h.2.2.2.2.1.trans h.2.2.2.1
      | plus => exact h.2.2.2.2.2.trans (h.2.2.2.2.1.trans h.2.2.2.1)
    exact (Real.exp_le_exp.mpr hb).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · simp only [hdiag, Real.exp_zero]
    norm_num
  · have h := hord r 0 w mu d hw hmd
    have hb : b mu sig ((r, 0), (r, w)) ≤ b d .plus ((r, 0), (r, w)) := by
      cases sig with
      | minus => exact h.1.trans (h.2.1.trans h.2.2.1)
      | plus => exact h.2.1.trans h.2.2.1
    exact (Real.exp_le_exp.mpr hb).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- In the fixed-root part of `sem-pol.b`, specialize the Dirac endpoint
mixture to obtain a density for the left endpoint and the common bridge kernel.
This is the Dirac-mixture derivation used in the KE49 Scheffé and common-bridge
repair of the printed slope-continuity argument. -/
private theorem window_eq_bridge_comp
    {z : GreensCDRP.NormalizedGreenFunction} {b : SignedCocycle} {l : ℝ} {sig : BusemannSign}
    {s t y : ℝ} (hst : s < t) {M : GreensCDRP.PathLaw s t}
    {G : ℝ → ℝ → GreensCDRP.PathLaw s t}
    (hM : GreensCDRP.IsM2MPolymer z 1 s t hst (backwardPolymerBoundaryMeasure b l sig s)
      (Measure.dirac y) G M)
    (κ : Kernel ℝ (GreensCDRP.Path s t))
    (hκ : ∀ w, κ w = (G w y).toMeasure)
    (hgreen : ∀ w, 0 ≤ GreensCDRP.greenFunction z 1 s w t y hst)
    (hi : Integrable (signedRecoveryIntegrand z (b l sig) s 0 s t y hst))
    (hpos : 0 < ∫ w, signedRecoveryIntegrand z (b l sig) s 0 s t y hst w) :
    ∃ P : ProbabilityMeasure ℝ,
      P.toMeasure = volume.withDensity (fun w => ENNReal.ofReal
        (signedRecoveryIntegrand z (b l sig) s 0 s t y hst w /
          (∫ v, signedRecoveryIntegrand z (b l sig) s 0 s t y hst v))) ∧
      M.toMeasure = κ ∘ₘ P.toMeasure := by
  let g := signedRecoveryIntegrand z (b l sig) s 0 s t y hst
  let c := ∫ w, g w
  let f : ℝ → ℝ := fun w => Real.exp (b l sig ((s, 0), (s, w)))
  let K : ℝ → ℝ := fun w => GreensCDRP.greenFunction z 1 s w t y hst
  have hKm : Measurable K :=
    ((GreensCDRP.sheGreen z 1).continuous.comp
      (show Continuous (fun w : ℝ => (⟨(s,w,t,y), hst⟩ :
        ↥GreensCDRP.strictTimeOrderedQuadruples)) by fun_prop)).measurable
  have hfm : Measurable f := (b l sig).continuous.measurable.comp (by fun_prop) |>.exp
  have hn (w : ℝ) : 0 ≤ g w := mul_nonneg (hgreen w) (Real.exp_pos _).le
  have hsplit (w : ℝ) : ENNReal.ofReal (g w) = ENNReal.ofReal (f w) * ENNReal.ofReal (K w) := by
    change ENNReal.ofReal (K w * f w) = _
    rw [ENNReal.ofReal_mul (hgreen w), mul_comm]
  -- The left endpoint law has density given by the Green function times the boundary density.
  have hpartition : GreensCDRP.measureToMeasurePartitionFunction z 1 s t hst
      (backwardPolymerBoundaryMeasure b l sig s) (Measure.dirac y) = ENNReal.ofReal c := by
    rw [GreensCDRP.measureToMeasurePartitionFunction, lintegral_dirac]
    change (∫⁻ w, ENNReal.ofReal (K w) ∂volume.withDensity
      (fun w => ENNReal.ofReal (f w))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal hKm.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    exact lintegral_congr fun w => (hsplit w).symm
  let m : Measure ℝ := volume.withDensity (fun w => ENNReal.ofReal (g w / c))
  have hc : 0 < c := hpos
  have hmass : m univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const c)
        (ae_of_all _ fun w => div_nonneg (hn w) hc.le), integral_div, div_self hc.ne',
      ENNReal.ofReal_one]
  let P : ProbabilityMeasure ℝ := ⟨m, ⟨hmass⟩⟩
  refine ⟨P, rfl, ?_⟩
  -- At a Dirac terminal point the endpoint mixture applies just this bridge kernel.
  ext A hA
  rw [(hM.2.2.2.2 A hA).2, hpartition, Measure.bind_apply hA κ.aemeasurable]
  simp_rw [lintegral_dirac]
  change (ENNReal.ofReal c)⁻¹ * (∫⁻ w, ENNReal.ofReal (K w) * (G w y).toMeasure A
    ∂volume.withDensity (fun w => ENNReal.ofReal (f w))) = ∫⁻ w, κ w A ∂m
  simp_rw [← hκ]
  have htest : Measurable (fun w => ENNReal.ofReal (K w) * κ w A) :=
    hKm.ennreal_ofReal.mul (κ.measurable_coe hA)
  have hnormalized : Measurable (fun w => ENNReal.ofReal (g w / c)) :=
    ((hKm.mul hfm).div_const c).ennreal_ofReal
  dsimp only [m]
  rw [lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal htest,
    lintegral_withDensity_eq_lintegral_mul _ hnormalized (κ.measurable_coe hA)]
  have hweighted : Measurable (fun w => ENNReal.ofReal (f w) *
      (ENNReal.ofReal (K w) * κ w A)) := hfm.ennreal_ofReal.mul htest
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ hweighted]
  apply lintegral_congr
  intro w
  rw [ENNReal.ofReal_div_of_pos hc, hsplit, div_eq_mul_inv]
  ac_rfl

set_option linter.unusedVariables false in
/-- The two continuity conclusions of `sem-pol.b`, assuming
`backward_polymer_window_characterization_provider` from
`KM-PROVE-MAIN-WINDOW`. The moving-root branch applies companion Theorem 2.15
on finite windows and supplies the omitted compact-exhaustion passage to the
past half-line. The fixed-root branch follows the flank bounds and one-sided
cocycle limits, with the KE49 repair deriving window total-variation convergence
by Scheffé for normalized endpoint densities and contraction through their
common bridge kernel. -/
theorem backward_polymer_continuity_provider_of_deps
    (h_backward_polymer_window_characterization_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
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
      (∀ (t y lam : ℝ) (sig : BusemannSign) (Q : ℝ → BackwardPolymerLaw t),
        (∀ x, is_backward_polymer (Z ω) (B ω) lam sig t x (Q x)) →
        backward_polymer_root_limit t y Q) ∧
      ∀ (s t y lam : ℝ), s < t → ∀ side : BusemannSign,
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam side t y Q →
          signed_polymer_window_limit (Z ω) (B ω) s t y lam side Q := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Intersect the window, cocycle, bridge and companion continuity events.
  obtain ⟨E, hEm, hE, hwindow⟩ :=
    h_backward_polymer_window_characterization_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨A, hAm, hA, hpath⟩ := original_busemann_path_event P.1 W hW Z hZ B hB
  have hfinite := (GreensCDRP.continuous_m2mPolymer_dirac_ae_provider _ P.1 W hW Z hZ).and
    ((GreensCDRP.existsUnique_p2pPolymer_ae_provider _ P.1 W hW Z hZ).and
      (GreensCDRP.existsUnique_m2mPolymer_ae_provider _ P.1 W hW Z hZ))
  have hpositive := cgh_green_positive_ae P.1 W hW Z hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hEm).mpr hE)
  have hAae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ A :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hAm).mpr hA)
  obtain ⟨N, hN, hNm, hnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (hEae.and (hAae.and (hpositive.and hfinite))))
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hnull, ?_⟩
  intro ω hω
  have hall := not_not.mp (fun hn => hω (hN hn))
  obtain ⟨hωE, hωA, hωpos, hcont, hp2p, hm2m⟩ := hall
  obtain ⟨_, hord, hadd, hside, hrec⟩ := hpath ω hωA
  have hwin := hwindow ω hωE
  constructor
  · intro t y lam sig Q hQ
    -- Apply the companion's weak continuity with fixed temperature and initial measure.
    apply tendsto_of_seq_tendsto
    intro x hx
    apply tendsto_backwardPolymerLaw_of_window_limits
    intro m
    let s : ℝ := t - (m + 1 : ℕ)
    have hst : s < t := sub_lt_self _ (by positivity)
    let f : ↥GreensCDRP.icm :=
      ⟨backwardPolymerBoundaryMeasure (B ω) lam sig s, (hwin lam sig s t y hst).1.exists.choose_spec.1⟩
    choose G hG using fun (β a b : ℝ) => (hp2p s a t b β hst).exists
    have hpair (p : ℝ × ℝ × ↥GreensCDRP.icm) :=
      GreensCDRP.Provider.dirac_endpoints_mem_icmm p.2.1 p.2.1 p.2.2.1 p.2.2.1
        p.2.2.2 p.2.2.2 4
    choose back hback hbackUnique using fun p : ℝ × ℝ × ↥GreensCDRP.icm =>
      hm2m p.1 s t hst p.2.2.1 (Measure.dirac p.2.1) (hpair p).1 (G p.1) (hG p.1)
    choose forward hforward using fun p : ℝ × ℝ × ↥GreensCDRP.icm =>
      (hm2m p.1 s t hst (Measure.dirac p.2.1) p.2.2.1 (hpair p).2 (G p.1) (hG p.1)).exists
    let : TopologicalSpace ↥GreensCDRP.icm := TopologicalSpace.induced
      (fun μ : ↥GreensCDRP.icm =>
        (⟨μ.1, Or.inl μ.2⟩ : ↥(GreensCDRP.icm ∪ {0}))) GreensCDRP.icmTopology
    have hc := (hcont s t hst back forward
      (fun p => ⟨G p.1, hback p⟩) (fun p => ⟨G p.1, hforward p⟩)).1
    -- Identify the chosen mixtures with the restrictions of the given laws.
    have heq (u : ℝ) : backwardPolymerWindowLaw s t (Q u) = back (1, u, f) := by
      obtain ⟨_, R, hR⟩ := (hwin lam sig s t u hst).2 (Q u) (hQ u)
      have hRG : R = G 1 := by
        funext a b
        exact (hp2p s a t b 1 hst).unique (hR.2.1 a b) (hG 1 a b)
      subst R
      exact hbackUnique (1, u, f) _ hR
    have hparam : Tendsto (fun n => ((1 : ℝ), x n, f)) atTop (𝓝 ((1 : ℝ), y, f)) :=
      tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds tendsto_const_nhds)
    simpa only [← heq, Function.comp_def] using (hc.continuousAt.tendsto.comp hparam)
  · intro s t y lam hst side Q hQ sig eps heps
    -- Reduce to a sequence of violations with slopes strictly between the two flanks.
    let L := match side with | .minus => 𝓝[<] lam | .plus => 𝓝[>] lam
    change ∀ᶠ mu in L, ∀ R : BackwardPolymerLaw t,
      is_backward_polymer (Z ω) (B ω) mu sig t y R →
        AppendixC.variationNorm (backwardPolymerWindowLaw s t R)
          (backwardPolymerWindowLaw s t Q) < eps
    by_contra hbad
    have hL : L ≤ 𝓝 lam := by cases side <;> exact nhdsWithin_le_nhds
    let : L.IsCountablyGenerated := by cases side <;> dsimp [L] <;> infer_instance
    have hrange : ∀ᶠ u in L, lam - 1 < u ∧ u < lam + 1 :=
      hL (Ioo_mem_nhds (by linarith) (by linarith))
    have hfreq : ∃ᶠ u in L, ∃ R : BackwardPolymerLaw t,
        is_backward_polymer (Z ω) (B ω) u sig t y R ∧
          eps ≤ AppendixC.variationNorm (backwardPolymerWindowLaw s t R)
            (backwardPolymerWindowLaw s t Q) := by
      intro hn
      apply hbad
      filter_upwards [hn] with u hu
      exact fun R hR => lt_of_not_ge (fun hge => hu ⟨R, hR, hge⟩)
    obtain ⟨mu, hmu, hseq⟩ := exists_seq_forall_of_frequently (hfreq.and_eventually hrange)
    choose R hR using fun n => (hseq n).1
    -- The same bridge family works at all slopes because its endpoints and Green field agree.
    obtain ⟨_, G, hG⟩ := (hwin lam side s t y hst).2 Q hQ
    let κ : Kernel ℝ (GreensCDRP.Path s t) := ⟨fun w => (G w y).toMeasure, by
      apply Measure.measurable_of_measurable_coe
      intro A hA
      exact (hG.2.2.2.2 A hA).1.comp (measurable_id.prodMk measurable_const)⟩
    let : IsMarkovKernel κ := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G w y).toMeasure)⟩
    have hGseq (n : ℕ) : GreensCDRP.IsM2MPolymer (Z ω) 1 s t hst
        (backwardPolymerBoundaryMeasure (B ω) (mu n) sig s) (Measure.dirac y) G
        (backwardPolymerWindowLaw s t (R n)) := by
      obtain ⟨_, F, hF⟩ := (hwin (mu n) sig s t y hst).2 (R n) (hR n).1
      have hFG : F = G := by
        funext a b
        exact (hp2p s a t b 1 hst).unique (hF.2.1 a b) (hG.2.1 a b)
      simpa only [hFG] using hF
    let g (l : ℝ) (τ : BusemannSign) :=
      signedRecoveryIntegrand (Z ω) (B ω l τ) s 0 s t y hst
    have hi (l : ℝ) (τ : BusemannSign) : Integrable (g l τ) :=
      (hrec s t s 0 y l τ hst).1
    have hmass (l : ℝ) (τ : BusemannSign) : 0 < ∫ w, g l τ w :=
      (hrec s t s 0 y l τ hst).2.1
    have hk (w : ℝ) : 0 ≤ GreensCDRP.greenFunction (Z ω) 1 s w t y hst :=
      mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) _).le
        (hωpos ⟨(s, w, t, y), hst.le⟩).le
    have hgn (l : ℝ) (τ : BusemannSign) (w : ℝ) : 0 ≤ g l τ w :=
      mul_nonneg (hk w) (Real.exp_pos _).le
    -- The signed cocycle limits give pointwise convergence of the unnormalized densities.
    have hpoint (w : ℝ) : Tendsto (fun n => g (mu n) sig w) atTop (𝓝 (g lam side w)) := by
      have hlim : Tendsto (fun n => B ω (mu n) sig ((s, 0), (s, w))) atTop
          (𝓝 (B ω lam side ((s, 0), (s, w)))) := by
        cases side with
        | minus => exact (hside s 0 s w lam sig).1.comp hmu
        | plus => exact (hside s 0 s w lam sig).2.comp hmu
      exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hlim)
    -- The two flanks, integrated by signed recovery, dominate the normalizers.
    have hdiag (l : ℝ) (τ : BusemannSign) (r : ℝ) : B ω l τ ((r, 0), (r, 0)) = 0 := by
      have h := hadd l τ r 0 r 0 r 0
      linarith
    have hbound (n : ℕ) (w : ℝ) :
        ‖g (mu n) sig w‖ ≤ g (lam - 1) .minus w + g (lam + 1) .plus w := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn _ _ _)]
      exact (mul_le_mul_of_nonneg_left
        (density_le_flanks hord hdiag s _ _ _ w (hseq n).2.1 (hseq n).2.2 sig)
        (hk w)).trans_eq (mul_add _ _ _)
    have hnorm : Tendsto (fun n => ∫ w, g (mu n) sig w) atTop (𝓝 (∫ w, g lam side w)) :=
      tendsto_integral_of_dominated_convergence _ (fun n => (hi _ _).aestronglyMeasurable)
        ((hi (lam - 1) .minus).add (hi (lam + 1) .plus))
        (fun n => ae_of_all _ (hbound n)) (ae_of_all _ hpoint)
    -- Normalize the left endpoint densities and apply Scheffé through the common bridge.
    obtain ⟨V, hV, hVcomp⟩ := window_eq_bridge_comp hst hG κ (fun _ => rfl) hk
      (hi lam side) (hmass lam side)
    choose U hU hUcomp using fun n => window_eq_bridge_comp hst (hGseq n) κ (fun _ => rfl) hk
      (hi (mu n) sig) (hmass (mu n) sig)
    let p (l : ℝ) (τ : BusemannSign) (w : ℝ) := g l τ w / (∫ v, g l τ v)
    have hp (l : ℝ) (τ : BusemannSign) : Integrable (p l τ) := (hi l τ).div_const _
    have hpn (l : ℝ) (τ : BusemannSign) : 0 ≤ᵐ[volume] p l τ :=
      ae_of_all _ fun w => div_nonneg (hgn l τ w) (hmass l τ).le
    have hlim : ∀ᵐ w ∂volume, Tendsto (fun n => p (mu n) sig w) atTop (𝓝 (p lam side w)) :=
      ae_of_all _ fun w => (hpoint w).div hnorm (hmass lam side).ne'
    have htv := PathLaws.tendsto_totalVariation_comp_of_ae_tendsto_density
      (fun _ => κ) volume U V (fun n => p (mu n) sig) (p lam side) (fun n => hp _ _)
      (hp _ _) (fun n => hpn _ _) (hpn _ _) hU hV hlim
    have htv' : Tendsto (fun n => AppendixC.variationNorm
        (backwardPolymerWindowLaw s t (R n)) (backwardPolymerWindowLaw s t Q)) atTop (𝓝 0) := by
      rw [← ENNReal.toReal_zero]
      simpa only [Function.comp_def, ← hUcomp, ← hVcomp, AppendixC.variationNorm] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htv
    have hevent : ∀ᶠ n in atTop, AppendixC.variationNorm
        (backwardPolymerWindowLaw s t (R n)) (backwardPolymerWindowLaw s t Q) < eps :=
      htv' (Iio_mem_nhds heps)
    obtain ⟨n, hn⟩ := hevent.exists
    exact (not_lt_of_ge (hR n).2) hn

/-- Provider interface for `sem-pol.b`, using the window characterization from
`KM-PROVE-MAIN-WINDOW`. -/
theorem backward_polymer_continuity_provider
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
      (∀ (t y lam : ℝ) (sig : BusemannSign) (Q : ℝ → BackwardPolymerLaw t),
        (∀ x, is_backward_polymer (Z ω) (B ω) lam sig t x (Q x)) →
        backward_polymer_root_limit t y Q) ∧
      ∀ (s t y lam : ℝ), s < t → ∀ side : BusemannSign,
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam side t y Q →
          signed_polymer_window_limit (Z ω) (B ω) s t y lam side Q := by
  exact backward_polymer_continuity_provider_of_deps
    backward_polymer_window_characterization_provider ι P W hW hrecall Z hZ B hB

end KPZErgodicity
end
