module

public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofs
public import KPZErgodicity.Frozen.Main.PolymerLimits.FinitePolymerWindowLaw
public import GreensCDRP.Polymer.EndpointFamilyMeasurable
public import PathLaws.Measure.CommonKernelVariation
public import KPZErgodicity.Main.Provider.PointLimit.PointBusemannLimits
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Main.Provider.BackwardPolymer.BackwardPolymerWindowCharacterization
public import KPZErgodicity.Main.Provider.LineLimit.LineBusemannLimits
public import KPZErgodicity.Main.Data.StaticSufficiency
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerBoundaryMeasure
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.HasBackwardSlope
public import KPZErgodicity.Frozen.Main.PolymerLimits.PointPolymerWindowLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.LinePolymerWindowLimit

@[expose] public section

namespace KPZErgodicity

open GreensCDRP MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

private theorem suffix_eq_comp {r s t : ℝ} (hrs : r < s) (hst : s < t)
    (M : PathLaw r t) (R : ℝ → PathLaw s t) (κ : Kernel ℝ (GreensCDRP.Path s t))
    [IsMarkovKernel κ] (hκ : ∀ w, κ w = (R w).toMeasure)
    (hcond : ∀ F : GreensCDRP.Path s t → ℝ, Measurable F → (∃ C : ℝ, ∀ X, |F X| ≤ C) →
      let u : Icc r t := ⟨s, hrs.le, hst.le⟩
      condExp (⨆ v : {v : Icc r t // v ≤ u},
        (borel ℝ).comap (fun X : GreensCDRP.Path r t => X v.1)) M.toMeasure
        (fun X => F (restrictPath hrs.le le_rfl X)) =ᵐ[M.toMeasure]
          fun X => pathExpectation (R (X u)) F) :
    (finitePolymerWindowLaw r s t hrs.le M).toMeasure =
      κ ∘ₘ M.toMeasure.map (fun X => X ⟨s, hrs.le, hst.le⟩) := by
  let u : Icc r t := ⟨s, hrs.le, hst.le⟩
  have heval : Measurable (fun X : GreensCDRP.Path r t => X u) := ContinuousMap.measurable_eval _
  have hrestrict : Measurable (restrictPath hrs.le (le_rfl : t ≤ t)) :=
    measurable_restrictPath _ _
  have hpast : (⨆ v : {v : Icc r t // v ≤ u},
      (borel ℝ).comap (fun X : GreensCDRP.Path r t => X v.1)) ≤
        (inferInstance : MeasurableSpace (GreensCDRP.Path r t)) :=
    iSup_le fun v => (ContinuousMap.measurable_eval v.1).comap_le
  apply Measure.ext
  intro A hA
  let F : GreensCDRP.Path s t → ℝ := A.indicator 1
  have hF : Measurable F := measurable_const.indicator hA
  have hbound : ∀ X, |F X| ≤ 1 := by
    intro X
    by_cases hx : X ∈ A <;> simp [F, hx]
  -- Integrate the suffix conditional identity for the indicator of A.
  have htotal := (integral_condExp hpast
    (f := fun X => F (restrictPath hrs.le le_rfl X)) (μ := M.toMeasure)).symm.trans
      (integral_congr_ae (hcond F hF ⟨1, hbound⟩))
  have hexpect (w : ℝ) : pathExpectation (R w) F = (κ w).real A := by
    simp only [pathExpectation, F, integral_indicator_one hA, hκ]
  simp_rw [hexpect] at htotal
  change (∫ X, F (restrictPath hrs.le le_rfl X) ∂M.toMeasure) =
    ∫ X, (κ (X u)).real A ∂M.toMeasure at htotal
  rw [← integral_map hrestrict.aemeasurable hF.aestronglyMeasurable] at htotal
  simp only [F, integral_indicator_one hA] at htotal
  have hmeas : Measurable (fun w => (κ w).real A) :=
    (κ.measurable_coe hA).ennreal_toReal
  have hright : (∫ X, (κ (X u)).real A ∂M.toMeasure) =
      ∫ w, (κ w).real A ∂M.toMeasure.map (fun X => X u) :=
    (integral_map heval.aemeasurable hmeas.aestronglyMeasurable).symm
  rw [hright] at htotal
  -- Probabilities of A are finite, so the real identity gives measure equality.
  have hint : Integrable (fun w => (κ w).real A) (M.toMeasure.map (fun X => X u)) := by
    apply (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hprob := congrArg ENNReal.ofReal htotal
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => ENNReal.toReal_nonneg)] at hprob
  simp_rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hprob
  rw [finitePolymerWindowLaw, ProbabilityMeasure.toMeasure_map,
    Measure.bind_apply hA κ.aemeasurable]
  exact hprob

/-- For the common-bridge route in the approved KM-Q2 D2 repair of th:weak-cv,
the fixed-terminal bridge represents both the retained suffix and the
boundary-start law. The suffix identity follows from the one-sided conditioning
input `m2mPolymer_condExp_suffix_ae`; the boundary identity follows from the
initial-boundary mixture input `icm_dirac_polymer_initial_marginal_ae_provider`. -/
theorem common_polymer_window_kernel_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t y : ℝ) (hst : s < t),
      ∃ κ : Kernel ℝ (GreensCDRP.Path s t), IsMarkovKernel κ ∧
        (∀ (r : ℝ) (hrs : r < s) (f : ↥icm) (M : PathLaw r t),
          is_icm_dirac_polymer (Z ω) r t (hrs.trans hst) f.1 y M →
          (finitePolymerWindowLaw r s t hrs.le M).toMeasure =
            κ ∘ₘ M.toMeasure.map (fun X => X ⟨s, hrs.le, hst.le⟩)) ∧
        ∀ (f : ↥icm) (M : PathLaw s t),
          is_icm_dirac_polymer (Z ω) s t hst f.1 y M →
          M.toMeasure = κ ∘ₘ M.toMeasure.map (fun X => X ⟨s, le_rfl, hst.le⟩) := by
  classical
  filter_upwards [existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ, m2mPolymer_condExp_suffix_ae Ω P W hW Z hZ,
    icm_dirac_polymer_dirac_iff_p2p_ae_provider P W hW Z hZ,
    icm_dirac_polymer_initial_marginal_ae_provider P W hW Z hZ] with ω hu hp hc hd hm
  intro s t y hst
  -- Choose the point-to-point laws and make their fixed-terminal slice a kernel.
  choose R hR using fun a b : ℝ => (hu s a t b 1 hst).exists
  have hrMeas : Measurable (fun w : ℝ => (R w y).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    exact (measurable_p2pPolymer_endpoint_family (Z ω) 1 s t hst R hR
      (fun a b => hp 1 s a t b hst (R a b) (hR a b)) A hA).comp
      (measurable_id.prodMk measurable_const)
  let κ : Kernel ℝ (GreensCDRP.Path s t) := ⟨fun w => (R w y).toMeasure, hrMeas⟩
  let : IsMarkovKernel κ := ⟨fun w => (R w y).property⟩
  have hdirac (w : ℝ) : is_icm_dirac_polymer (Z ω) s t hst (Measure.dirac w) y (R w y) :=
    (hd s w t y hst (R w y)).mpr (hR w y)
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · intro r hrs f M hM
    -- The one-sided conditioning result identifies the suffix using the same κ.
    apply suffix_eq_comp hrs hst M (fun w => R w y) κ (fun _ => rfl)
    intro F hF hbound
    exact (hc 1 r s t hrs hst f ⟨Measure.dirac y, (hdirac y).1⟩ M hM.2
      (fun w => R w y) (fun w => (hdirac w).2) F hF hbound).2.2.2.2
  · intro f M hM
    -- At the initial boundary the defining mixture already gives this bridge.
    obtain ⟨hden, hmap, _⟩ := hm s t hst f y M hM
    obtain ⟨Q, hQ⟩ := hM.2
    apply Measure.ext
    intro A hA
    have hcomp (w : ℝ) : Q w y = R w y := (hu s w t y 1 hst).unique (hQ.2.1 w y) (hR w y)
    rw [hmap, piRfKernel, dite_eq_left rfl, Measure.bind_apply hA κ.aemeasurable,
      (hQ.2.2.2.2 _ hA).2, measureToMeasurePartitionFunction]
    simp_rw [lintegral_dirac, hcomp]
    let D := superposition (Z ω) 1 s t y hst f.1
    let g := fun w => ENNReal.ofReal (sheGreen (Z ω) 1 ⟨(s,w,t,y),hst⟩)
    have hg : Measurable g := (show Continuous (fun w : ℝ =>
      sheGreen (Z ω) 1 ⟨(s,w,t,y),hst⟩) by fun_prop).measurable.ennreal_ofReal
    have hκA : Measurable (fun w => κ w A) := κ.measurable_coe hA
    change D⁻¹ * (∫⁻ w, g w * κ w A ∂f.1) =
      ∫⁻ w, κ w A ∂f.1.withDensity (fun w => g w / D)
    rw [lintegral_withDensity_eq_lintegral_mul _ (hg.div_const _) hκA,
      ← lintegral_const_mul _ (show Measurable (fun w => g w * κ w A) from hg.mul hκA)]
    apply lintegral_congr
    intro w
    change D⁻¹ * (g w * κ w A) = (g w / D) * κ w A
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm D⁻¹ (g w)]


private theorem eventually_comap_atBot_iff {α : Type*} (r : α → ℝ) (p : α → Prop) :
    (∀ᶠ a in comap r atBot, p a) ↔ ∃ R : ℝ, ∀ a, r a ≤ R → p a := by
  rw [eventually_comap, eventually_atBot]
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R, fun a ha => hR (r a) ha a rfl⟩
  · rintro ⟨R, hR⟩
    exact ⟨R, fun b hb a hab => hR a (hab.symm ▸ hb)⟩

private theorem exists_ratio_endpoint_radius (s w t y : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ((t,y),(s,w)) ∈ ratioEndpointBox C := by
  let C := |t| + |y| + |s| + |w| + 1
  have ht := abs_nonneg t
  have hy := abs_nonneg y
  have hs := abs_nonneg s
  have hw := abs_nonneg w
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  change |t| ≤ C ∧ |y| ≤ C ∧ |s| ≤ C ∧ |w| ≤ C
  exact ⟨by dsimp [C]; linarith, by dsimp [C]; linarith,
    by dsimp [C]; linarith, by dsimp [C]; linarith⟩

private theorem superposition_slice_toReal
    (z : NormalizedGreenFunction) {r t y : ℝ} (hrt : r < t) (d : ℝ → ℝ)
    (hd : Measurable d) (hd₀ : ∀ x, 0 ≤ d x)
    (hz : ∀ x, 0 ≤ AppendixC.green z r x t y hrt)
    (hi : Integrable (fun x => AppendixC.green z r x t y hrt * d x)) :
    (superposition z 1 r t y hrt (volume.withDensity (fun x => ENNReal.ofReal (d x)))).toReal =
      ∫ x, AppendixC.green z r x t y hrt * d x := by
  have hg : Measurable (fun x => AppendixC.green z r x t y hrt) :=
    (show Continuous (fun x : ℝ => sheGreen z 1 ⟨(r,x,t,y),hrt⟩) by fun_prop).measurable
  have he : superposition z 1 r t y hrt (volume.withDensity (fun x => ENNReal.ofReal (d x))) =
      ∫⁻ x, ENNReal.ofReal (AppendixC.green z r x t y hrt * d x) := by
    change (∫⁻ x, ENNReal.ofReal (AppendixC.green z r x t y hrt) ∂
        volume.withDensity (fun x => ENNReal.ofReal (d x))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal hg.ennreal_ofReal]
    apply lintegral_congr
    intro x
    rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul (hz x)]
  have hn := ae_of_all volume fun x => mul_nonneg (hz x) (hd₀ x)
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]

private theorem tendsto_point_window_ratio
    {z : NormalizedGreenFunction} {b : SignedCocycle} {lam : equalSignDomain b}
    (hpoint : is_point_busemann_limit z b lam)
    {R s t y w : ℝ} (hRs : R < s) (hR₀ : R < 0) (hst : s < t)
    (p : Iic t → ℝ) (hp : has_backward_slope t p lam.1)
    (hz : ∀ a x c v (hac : a < c), 0 ≤ AppendixC.green z a x c v hac) :
    Tendsto (fun r : Iic R =>
      let x := p ⟨r.1, ((r.2.trans_lt hRs).trans hst).le⟩
      (superposition z 1 r.1 s w (r.2.trans_lt hRs) (Measure.dirac x)).toReal /
      (superposition z 1 r.1 t y ((r.2.trans_lt hRs).trans hst) (Measure.dirac x)).toReal)
      (comap Subtype.val atBot) (𝓝 (Real.exp (unsignedBusemann b lam ((t,y),(s,w))))) := by
  let τ : Iic R → BackwardPolymerTime t :=
    fun r => ⟨r.1, ((r.2.trans_lt hRs).trans hst).le, r.2.trans_lt hR₀⟩
  have hτ : Tendsto τ (comap Subtype.val atBot) (backwardPolymerTimeFilter t) :=
    tendsto_comap_iff.mpr tendsto_comap
  have hslope := hp.comp hτ
  -- Order the comparison endpoints so that the ratio has the terminal partition below.
  obtain ⟨C, hC, hq⟩ := exists_ratio_endpoint_radius s w t y
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨S, δ, _, hδ, hS⟩ := hpoint C eps hC heps
  have htime : ∀ᶠ r : Iic R in comap Subtype.val atBot, r.1 ≤ S :=
    tendsto_comap.eventually (eventually_le_atBot S)
  filter_upwards [htime, Metric.tendsto_nhds.mp hslope δ hδ] with r hr hcone
  change dist (p ⟨r.1, (τ r).2.1⟩ / r.1) (-lam.1) < δ at hcone
  rw [Real.dist_eq, sub_neg_eq_add] at hcone
  obtain ⟨v, ⟨hrt, hrs, _, rfl⟩, hv⟩ := hS r.1 hr _ hcone _ hq
  dsimp only
  rw [Real.dist_eq]
  simp only [superposition, lintegral_dirac]
  change |(ENNReal.ofReal (AppendixC.green z r.1 (p ⟨r.1, (τ r).2.1⟩) s w hrs)).toReal /
    (ENNReal.ofReal (AppendixC.green z r.1 (p ⟨r.1, (τ r).2.1⟩) t y hrt)).toReal - _| < eps
  rw [ENNReal.toReal_ofReal (hz _ _ _ _ hrs), ENNReal.toReal_ofReal (hz _ _ _ _ hrt)]
  exact hv

private theorem tendsto_line_window_ratio
    {z : NormalizedGreenFunction} {b : SignedCocycle} {lam : equalSignDomain b}
    {f : AppendixC.InitialDatum}
    (hline : is_line_busemann_limit z b lam f) (hf : ∀ r, Measurable (f r))
    {R s t y w : ℝ} (hRs : R < s) (hR₀ : R < 0) (hst : s < t)
    (hz : ∀ a x c v (hac : a < c), 0 ≤ AppendixC.green z a x c v hac) :
    Tendsto (fun r : Iic R =>
      let μ := initialDatumSliceMeasure f ⟨r.1, (r.2.trans_lt hR₀).le⟩
      (superposition z 1 r.1 s w (r.2.trans_lt hRs) μ).toReal /
      (superposition z 1 r.1 t y ((r.2.trans_lt hRs).trans hst) μ).toReal)
      (comap Subtype.val atBot) (𝓝 (Real.exp (unsignedBusemann b lam ((t,y),(s,w))))) := by
  obtain ⟨C, hC, hq⟩ := exists_ratio_endpoint_radius s w t y
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨S, _, hS⟩ := hline C eps hC heps
  have htime : ∀ᶠ r : Iic R in comap Subtype.val atBot, r.1 ≤ S :=
    tendsto_comap.eventually (eventually_le_atBot S)
  filter_upwards [htime] with r hr
  let a : AppendixC.NonpositiveTime := ⟨r.1, (r.2.trans_lt hR₀).le⟩
  obtain ⟨v, hrat, hv⟩ := hS a hr _ hq
  obtain ⟨hrt, hrs, hn, hd, rfl⟩ := hrat
  simp only [AppendixC.positive_finite_integral, integrableOn_univ, setIntegral_univ] at hn hd hv
  have hsmeas : Measurable (fun x => (f a x : ℝ)) := (hf a).subtype_val
  have hsnonneg (x : ℝ) : 0 ≤ (f a x : ℝ) := (f a x).property.le
  change dist ((superposition z 1 a.1 s w hrs (initialDatumSliceMeasure f a)).toReal /
    (superposition z 1 a.1 t y hrt (initialDatumSliceMeasure f a)).toReal) _ < eps
  rw [Real.dist_eq, initialDatumSliceMeasure,
    superposition_slice_toReal z hrs _ hsmeas hsnonneg (fun x => hz _ x _ _ hrs) hn.1,
    superposition_slice_toReal z hrt _ hsmeas hsnonneg (fun x => hz _ x _ _ hrt) hd.1]
  exact hv

private theorem tendsto_window_variation
    {α X : Type*} [MeasurableSpace X] {l : Filter α} [l.IsCountablyGenerated]
    (κ : Kernel ℝ X) [IsMarkovKernel κ]
    (M : α → ProbabilityMeasure X) (N : ProbabilityMeasure X)
    (P : α → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (d : α → ℝ → ℝ) (g : ℝ → ℝ)
    (hM : ∀ r, (M r).toMeasure = κ ∘ₘ (P r).toMeasure)
    (hN : N.toMeasure = κ ∘ₘ Q.toMeasure)
    (hP : ∀ r, (P r).toMeasure = volume.withDensity (fun w => ENNReal.ofReal (d r w)))
    (hQ : Q.toMeasure = volume.withDensity (fun w => ENNReal.ofReal (g w)))
    (hd : ∀ r, Integrable (d r)) (hg : Integrable g)
    (hd₀ : ∀ r w, 0 ≤ d r w) (hg₀ : ∀ w, 0 ≤ g w)
    (hlim : ∀ w, Tendsto (fun r => d r w) l (𝓝 (g w))) :
    Tendsto (fun r => AppendixC.variationNorm (M r) N) l (𝓝 0) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro a ha
  -- The normalized marginals converge by Scheffé, and the common bridge contracts variation.
  have hTV := PathLaws.tendsto_totalVariation_comp_of_ae_tendsto_density
    (fun _ => κ) volume (fun n => P (a n)) Q (fun n => d (a n)) g
    (fun n => hd (a n)) hg (fun n => ae_of_all _ (hd₀ (a n))) (ae_of_all _ hg₀)
    (fun n => hP (a n)) hQ (ae_of_all _ fun w => (hlim w).comp ha)
  have hReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hTV
  simpa only [ENNReal.toReal_zero, Function.comp_def, AppendixC.variationNorm, hM, hN]
    using hReal

private theorem dirac_mem_icm (x : ℝ) : Measure.dirac x ∈ icm := by
  refine ⟨Measure.dirac_ne_zero, fun a _ => ?_⟩
  rw [lintegral_dirac]
  exact ENNReal.ofReal_lt_top

private theorem completed_ae {P : Measure HermiteSobolev.HDual} {p : HermiteSobolev.HDual → Prop}
    (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, p ω :=
  (Measure.ae_completion P).symm ▸ h

set_option linter.unusedVariables false in
/-- At a nonexceptional slope, the point-start and line-start CDRP laws converge
in variation on every retained window (th:weak-cv), following the approved
KM-Q2 D2 repair. That repair identifies both normalized left-end densities by
their point and line partition ratios, identifies their common limit using
WINDOW and sign agreement, applies Scheffé, and contracts through the common
fixed-terminal bridge. The bridge is derived here from the one-sided
conditioning and boundary-mixture inputs. The window identification uses
`backward_polymer_window_characterization_provider` from
KM-PROVE-MAIN-WINDOW, and the line ratio limit uses
`line_busemann_limits_provider` from KM-PROVE-MAIN-LINE. -/
theorem backward_polymer_thermodynamic_limits_provider_of_deps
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
    (h_line_busemann_limits_provider :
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
          (∀ (lam : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
            ∀ C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
              ∃ R : ℝ, R < 0 ∧ ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R →
                ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
                  is_line_source_ratio (Z ω) f r q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
                  is_flank_recovery_sum (Z ω) (B ω lam .plus) (B ω lam .minus) q upper ∧
                  is_flank_recovery_sum (Z ω) (B ω lam .minus) (B ω lam .plus) q lower ∧
                  ratio ≤ (1 + eps) ^ 3 * upper ∧
                  (1 + eps) ^ (-4 : ℤ) * lower ≤ ratio) ∧
          ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
            ∃ hlam : lam ∈ equalSignDomain (B ω),
              ∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
                is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ f)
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
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
          ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
            ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
              is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              point_polymer_window_limit (Z ω) s t y hst p Q ∧
              line_polymer_window_limit (Z ω) s t y hst f Q := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨Ew, hEwm, hEw, hwindow⟩ :=
    h_backward_polymer_window_characterization_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨El, hElm, hEl, hline⟩ := h_line_busemann_limits_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨Ep, hEpm, hEp, hpoint⟩ := point_busemann_limits_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨Eb, hEbm, hEb, hb⟩ := (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.2
  have hfinite := completed_ae (common_polymer_window_kernel_ae P.1 W hW Z hZ)
  have hpos := completed_ae (isRnField_ae_positive HermiteSobolev.HDual P.1 W hW Z hZ)
  have hinit := completed_ae (icm_dirac_polymer_initial_marginal_ae_provider P.1 W hW Z hZ)
  have hinter := completed_ae (icm_dirac_polymer_interior_density_ae_provider P.1 W hW Z hZ)
  have hcoord := completed_ae (finite_polymer_coordinate_kernel_ae P.1 W hW Z hZ)
  have hex := completed_ae (existsUnique_icm_dirac_polymer_ae_provider P.1 W hW Z hZ)
  have hdirac := completed_ae (icm_dirac_polymer_dirac_iff_p2p_ae_provider P.1 W hW Z hZ)
  -- Intersect the ratio, window, recovery and finite-polymer events before choosing parameters.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hEw' : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ Ew :=
    (mem_ae_iff_prob_eq_one hEwm).mpr hEw
  have hEl' : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ El :=
    (mem_ae_iff_prob_eq_one hElm).mpr hEl
  have hEp' : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ Ep :=
    (mem_ae_iff_prob_eq_one hEpm).mpr hEp
  have hEb' : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ Eb :=
    (mem_ae_iff_prob_eq_one hEbm).mpr hEb
  have hfull := hEw'.and (hEl'.and (hEp'.and hEb'))
  have hgood := hfull.and (hfinite.and (hpos.and
    (hinit.and (hinter.and (hcoord.and (hex.and hdirac))))))
  obtain ⟨E, hEae, hEm, hE⟩ := hgood.exists_measurable_mem
  refine ⟨E, hEm, (mem_ae_iff_prob_eq_one hEm).mp hEae, ?_⟩
  intro ω hω lam hnon t y f hf p hp s hst sig Q hQ
  obtain ⟨⟨hw, hl, hpt, hb'⟩, hk, hpos', hinit', hinter', hcoord', hex', hdirac'⟩ := hE ω hω
  obtain ⟨hlam, hpoint'⟩ := (hpoint ω hpt).2 lam hnon
  obtain ⟨_, hline'⟩ := (hline ω hl).2 lam hnon
  have hsign (q : (ℝ × ℝ) × (ℝ × ℝ)) :
      unsignedBusemann (B ω) ⟨lam, hlam⟩ q = B ω lam sig q := by
    cases sig
    · rfl
    · exact congrArg (fun b : ContinuousCocycle => b q) hlam
  let z := Z ω
  let b := B ω lam sig
  have hz (a x c v : ℝ) (hac : a < c) : 0 ≤ AppendixC.green z a x c v hac :=
    (mul_pos (HeatKernel.heat_pos (sub_pos.mpr hac) _) (hpos' a x c v 1 hac.le)).le
  obtain ⟨κ, hκ, hcut, hboundary⟩ := hk s t y hst
  -- Window characterization and recovery identify the normalized left endpoint density.
  let N := backwardPolymerWindowLaw s t Q
  have hN := (hwindow ω hw lam sig s t y hst).2 Q hQ
  let μ₀ : ↥icm := ⟨backwardPolymerBoundaryMeasure (B ω) lam sig s, hN.1⟩
  let Qs := N.map (fun X => X ⟨s, le_rfl, hst.le⟩)
  let k (w : ℝ) := AppendixC.green z s w t y hst
  let g (w : ℝ) := k w * Real.exp (b ((t,y),(s,w)))
  let profile (w : ℝ) := Real.exp (b ((s,0),(s,w)))
  let D := Real.exp (b ((s,0),(t,y)))
  have hprofile : Measurable profile :=
    (Real.continuous_exp.comp (b.continuous.comp (by fun_prop))).measurable
  have hkMeas : Measurable k :=
    (show Continuous (fun w : ℝ => sheGreen z 1 ⟨(s,w,t,y),hst⟩) by fun_prop).measurable
  have hrec := (hb ω hb').2.2.2.2 s t s 0 y lam sig hst
  have hint : Integrable (fun w => k w * profile w) := hrec.1
  have hnorm : (superposition z 1 s t y hst μ₀.1).toReal = D :=
    (superposition_slice_toReal z hst profile hprofile (fun _ => (Real.exp_pos _).le)
      (fun w => hz s w t y hst) hint).trans hrec.2.2.symm
  have hnormalized (w : ℝ) : g w = k w * profile w / D := by
    have hadd := (hb ω hb').2.2.1 lam sig s 0 t y s w
    have hsub : b ((t,y),(s,w)) = b ((s,0),(s,w)) - b ((s,0),(t,y)) :=
      eq_sub_of_add_eq (add_comm _ _ |>.trans hadd)
    change k w * Real.exp (b ((t,y),(s,w))) =
      k w * Real.exp (b ((s,0),(s,w))) / Real.exp (b ((s,0),(t,y)))
    rw [hsub, Real.exp_sub, mul_div_assoc]
  have hg : Integrable g := by
    rw [funext hnormalized]
    exact hint.div_const D
  have hg₀ (w : ℝ) : 0 ≤ g w := mul_nonneg (hz s w t y hst) (Real.exp_pos _).le
  obtain ⟨_, hmap, hdensity, _⟩ := hinit' s t hst μ₀ y N hN
  have hQs : Qs.toMeasure = volume.withDensity (fun w => ENNReal.ofReal (g w)) := by
    have hbase := hmap.trans hdensity
    change Qs.toMeasure = μ₀.1.withDensity (fun w =>
      ENNReal.ofReal (k w / (superposition z 1 s t y hst μ₀.1).toReal)) at hbase
    rw [hbase, hnorm]
    change (volume.withDensity (fun w => ENNReal.ofReal (profile w))).withDensity
      (fun w => ENNReal.ofReal (k w / D)) = _
    rw [← withDensity_mul _ hprofile.ennreal_ofReal (hkMeas.div_const D).ennreal_ofReal]
    refine congrArg volume.withDensity (funext fun w => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hnormalized,
      mul_comm (profile w), div_mul_eq_mul_div]
  have hNK : N.toMeasure = κ ∘ₘ Qs.toMeasure := hboundary μ₀ N hN
  -- For either starting family, read the cut marginal from the interior density.
  have happrox (R : ℝ) (hRs : R < s) (μ : Iic R → ↥icm)
      (hlim : ∀ w, Tendsto (fun r : Iic R =>
        (superposition z 1 r.1 s w (r.2.trans_lt hRs) (μ r).1).toReal /
        (superposition z 1 r.1 t y ((r.2.trans_lt hRs).trans hst) (μ r).1).toReal)
        (comap Subtype.val atBot) (𝓝 (Real.exp (b ((t,y),(s,w))))))
      (eps : ℝ) (heps : 0 < eps) :
      ∀ᶠ r : Iic R in comap Subtype.val atBot,
        ∃ M : PathLaw r.1 t, is_icm_dirac_polymer z r.1 t
          ((r.2.trans_lt hRs).trans hst) (μ r).1 y M ∧
          AppendixC.variationNorm (finitePolymerWindowLaw r.1 s t (r.2.trans_lt hRs).le M) N < eps := by
    have hrs (r : Iic R) := r.2.trans_lt hRs
    choose M hM using fun r : Iic R => (hex' r.1 t ((hrs r).trans hst) (μ r) y).exists
    let Ms (r : Iic R) := (M r).map (fun X => X ⟨s, (hrs r).le, hst.le⟩)
    let F (r : Iic R) := finitePolymerWindowLaw r.1 s t (hrs r).le (M r)
    let d (r : Iic R) (w : ℝ) := k w *
      (superposition z 1 r.1 s w (hrs r) (μ r).1).toReal /
      (superposition z 1 r.1 t y ((hrs r).trans hst) (μ r).1).toReal
    have hMs (r : Iic R) : (Ms r).toMeasure =
        volume.withDensity (fun w => ENNReal.ofReal (d r w)) ∧ Integrable (d r) := by
      obtain ⟨_, hden, hd, hi, _⟩ := hinter' r.1 s t (hrs r) hst (μ r) y
      exact ⟨(hcoord' r.1 s t (hrs r).le hst (μ r) y (M r) (hM r) hden).trans hd, hi⟩
    have hd₀ (r : Iic R) (w : ℝ) : 0 ≤ d r w :=
      div_nonneg (mul_nonneg (hz s w t y hst) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have hdlim (w : ℝ) : Tendsto (fun r => d r w) (comap Subtype.val atBot) (𝓝 (g w)) := by
      simp only [d, g, mul_div_assoc]
      exact (hlim w).const_mul (k w)
    -- Scheffé at the cut and the common bridge give variation convergence on the window.
    have hTV := tendsto_window_variation κ F N Ms Qs d g
      (fun r => hcut r.1 (hrs r) (μ r) (M r) (hM r)) hNK
      (fun r => (hMs r).1) hQs (fun r => (hMs r).2) hg hd₀ hg₀ hdlim
    exact ((tendsto_order.mp hTV).2 eps heps).mono fun r h => ⟨M r, hM r, h⟩
  constructor
  · intro eps heps
    -- Use the point ratio with the prescribed starting positions.
    let R₀ := min s 0 - 1
    have hRs : R₀ < s := (sub_lt_self _ zero_lt_one).trans_le (min_le_left s 0)
    have hR₀ : R₀ < 0 := (sub_lt_self _ zero_lt_one).trans_le (min_le_right s 0)
    let x (r : Iic R₀) := p ⟨r.1, ((r.2.trans_lt hRs).trans hst).le⟩
    let μ (r : Iic R₀) : ↥icm := ⟨Measure.dirac (x r), dirac_mem_icm (x r)⟩
    have hlim w := tendsto_point_window_ratio hpoint' hRs hR₀ hst p hp hz (y := y) (w := w)
    simp only [hsign] at hlim
    obtain ⟨S, hS⟩ := (eventually_comap_atBot_iff _ _).mp (happrox R₀ hRs μ hlim eps heps)
    refine ⟨min R₀ S, (min_le_left _ _).trans_lt hRs, ?_⟩
    intro r hr
    let a : Iic R₀ := ⟨r.1, hr.trans (min_le_left _ _)⟩
    obtain ⟨M, hM, hTV⟩ := hS a (hr.trans (min_le_right _ _))
    exact ⟨M, (hdirac' r.1 (x a) t y (r.2.trans hst) M).mp hM, hTV⟩
  · intro eps heps
    -- Restrict to times when the line slice belongs to the finite-polymer domain.
    have hada := eventually_slice_mem_icm_of_mem_initial_data_class_provider lam f hf
    obtain ⟨S₀, hS₀⟩ := (eventually_comap_atBot_iff _ _).mp hada
    let R₀ := min S₀ (min s 0 - 1)
    have hRmin : R₀ < min s 0 := (min_le_right _ _).trans_lt (sub_lt_self _ zero_lt_one)
    have hRs : R₀ < s := hRmin.trans_le (min_le_left s 0)
    have hR₀ : R₀ < 0 := hRmin.trans_le (min_le_right s 0)
    let μ (r : Iic R₀) : ↥icm := ⟨initialDatumSliceMeasure f ⟨r.1, (r.2.trans_lt hR₀).le⟩,
      hS₀ ⟨r.1, r.2.trans_lt hR₀⟩ (r.2.trans (min_le_left _ _))⟩
    have hlineLimit : is_line_busemann_limit z (B ω) ⟨lam, hlam⟩ f := hline' f hf
    have hlim w := tendsto_line_window_ratio hlineLimit hf.1 hRs hR₀ hst hz (y := y) (w := w)
    simp only [hsign] at hlim
    obtain ⟨S, hS⟩ := (eventually_comap_atBot_iff _ _).mp (happrox R₀ hRs μ hlim eps heps)
    refine ⟨min R₀ S, (min_le_left _ _).trans_lt hRmin, ?_⟩
    intro r hr
    let a : Iic R₀ := ⟨r.1, hr.trans (min_le_left _ _)⟩
    obtain ⟨M, hM, hTV⟩ := hS a (hr.trans (min_le_right _ _))
    exact ⟨a.2.trans_lt hRs, M, hM, hTV⟩

/-- For `th:weak-cv`, the point and line window limits follow from the
approved backward window characterization and line Busemann limits. -/
theorem backward_polymer_thermodynamic_limits_provider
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
      ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
          ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
            ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
              is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              point_polymer_window_limit (Z ω) s t y hst p Q ∧
              line_polymer_window_limit (Z ω) s t y hst f Q := by
  exact backward_polymer_thermodynamic_limits_provider_of_deps
    backward_polymer_window_characterization_provider line_busemann_limits_provider
    ι P W hW hrecall Z hZ B hB

end KPZErgodicity
