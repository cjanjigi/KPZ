module

public import KPZErgodicity.Frozen.Main.Busemann.BusemannEternalDomain
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowthError
public import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
public import KPZErgodicity.Frozen.Main.Evolution.SheSolutionValueExistsUnique
public import KPZInvariance.SettingAux

/-! The signed Busemann exponential gives an eternal SHE profile (`Shela`, `SHE`). -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- Anchored spatial growth gives SHE initial data, via the Gaussian envelope estimate
`KPZInvariance.integrable_gaussian_exp_of_linear_envelope`. -/
theorem she_initial_data_of_anchored_spatial_growth (b : ContinuousCocycle) (s lam : ℝ)
    (hgrowth : Tendsto (busemannAnchoredSpatialGrowthError b lam s)
      (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0)) :
    GreensCDRP.she_initial_data (fun y => Real.exp (b ((0,0),(s,y)))) := by
  let f : C(ℝ, ℝ) := ⟨fun y => b ((0,0),(s,y)), b.continuous.comp (by fun_prop)⟩
  -- The asymptotic error is bounded by one times the absolute spatial coordinate.
  have hsmall := (ENNReal.tendsto_nhds_zero.mp hgrowth) (ENNReal.ofReal 1)
    (ENNReal.ofReal_pos.mpr zero_lt_one)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp hsmall)
  let L := max 1 R
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left 1 R)
  have htail (y : ℝ) (hy : L ≤ |y|) : f y ≤ (|lam| + 1) * |y| := by
    have hypos : 0 < |y| := hL.trans_le hy
    let y' : {x : ℝ // x ≠ 0} := ⟨y, abs_pos.mp hypos⟩
    have hscaled := hR |y| ((le_max_right 1 R).trans hy) y' rfl
    have hreal : |y|⁻¹ * |f y - lam * y| ≤ 1 :=
      (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hscaled
    have herr : |f y - lam * y| ≤ |y| := by
      have hdiv : |f y - lam * y| / |y| ≤ 1 := by
        simpa only [div_eq_mul_inv, mul_comm] using hreal
      simpa only [one_mul] using (div_le_iff₀ hypos).mp hdiv
    have htilt : lam * y ≤ |lam| * |y| := (le_abs_self _).trans_eq (abs_mul lam y)
    calc
      f y = lam * y + (f y - lam * y) := by ring
      _ ≤ |lam| * |y| + |y| := add_le_add htilt ((le_abs_self _).trans herr)
      _ = (|lam| + 1) * |y| := by ring
  -- Continuity supplies the missing bound on the compact spatial interval.
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image
    (f.continuous.continuousOn (s := Set.Icc (-L) L))
  have henv (y : ℝ) : f y ≤ max A 0 + (|lam| + 1) * |y| := by
    by_cases hy : L ≤ |y|
    · exact (htail y hy).trans (le_add_of_nonneg_left (le_max_right _ _))
    · have hmem : y ∈ Set.Icc (-L) L := abs_le.mp (le_of_not_ge hy)
      exact ((hA ⟨y, hmem, rfl⟩).trans (le_max_left _ _)).trans
        (le_add_of_nonneg_right (by positivity))
  -- The accepted envelope estimate gives every positive Gaussian weight.
  exact ⟨(Real.continuous_exp.comp f.continuous).measurable.aemeasurable,
    fun y => Real.exp_pos (f y),
    KPZInvariance.integrable_gaussian_exp_of_linear_envelope f (max A 0) (|lam| + 1) henv⟩

set_option linter.unusedVariables false in
/-- On one full-measure event, every signed exponential Busemann profile solves
the SHE at every restart (`Shela`, `SHE`). This uses the anchored spatial growth
theorem `busemann_anchored_spatial_growth_provider` (`bus:exp'`) from
`KM-PROVE-MAIN-SPATIAL-GROWTH`. -/
theorem busemann_eternal_domain_ae_provider_of_deps
    (h_busemann_anchored_spatial_growth_provider :
      ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
        (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
        (hW : GreensCDRP.IsWhiteNoise P.1 W)
        (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
          W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
        (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
        (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
        (B : HermiteSobolev.HDual → SignedCocycle)
        (hB : is_original_noise_busemann P.1 W Z B),
        ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
          ∀ (t lam : ℝ) (sig : BusemannSign),
            Tendsto (busemannAnchoredSpatialGrowthError (B ω lam sig) lam t)
              (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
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
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, B ω ∈ busemannEternalDomain (Z ω) := by
  obtain ⟨_, _, _, A, hAm, hAone, hA⟩ :=
    original_busemann_properties_provider ι P W hW hrecall Z hZ B hB
  have hgrowth := h_busemann_anchored_spatial_growth_provider ι P W hW hrecall Z hZ B hB
  set_option linter.style.haveILetI false in
  have hvalues : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ f : ℝ → ℝ, GreensCDRP.she_initial_data f →
        ∀ (s t y : ℝ) (hst : s < t),
          ∃! v : ℝ, GreensCDRP.she_solution_value (Z ω) 1 s t y hst f v := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    letI : IsProbabilityMeasure P.1 := P.2.1
    exact she_solution_value_existsUnique P.1 W hW Z hZ
  -- Keep one event before choosing a slope, sign, or restart.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure P.1 := P.2.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hAae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ A :=
    (mem_ae_iff_prob_eq_one hAm).mpr hAone
  have heternal : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω ∈ busemannEternalDomain (Z ω) := by
    filter_upwards [hAae, hgrowth, hvalues] with ω hω hgrowth hvalues
    obtain ⟨_, _, hadd, _, hrec⟩ := hA ω hω
    refine ⟨?_, ?_⟩
    · -- Cocycle additivity (`Bproc.b`) at the repeated origin fixes the normalization.
      intro lam sig
      have h := hadd lam sig 0 0 0 0 0 0
      exact add_left_cancel (h.trans (add_zero _).symm)
    · intro lam sig s t x hst
      let b := B ω lam sig
      let f (y : ℝ) := Real.exp (b ((0,0),(s,y)))
      let v := Real.exp (b ((0,0),(t,x)))
      have hf : GreensCDRP.she_initial_data f :=
        she_initial_data_of_anchored_spatial_growth b s lam (hgrowth s lam sig)
      obtain ⟨u, hu, _⟩ := hvalues f hf s t x hst
      -- Apply `NEBus2` with the same anchor and the chosen restart time.
      obtain ⟨_, _, hrec⟩ := hrec s t 0 0 x lam sig hst
      let g (y : ℝ) := GreensCDRP.greenFunction (Z ω) 1 s y t x hst
      change v = ∫ y, g y * f y at hrec
      -- The SHE superposition identity (`NEind`) gives the same restart integral.
      have hu_integral : u = ∫ y, g y * f y := hu.2.2.2.2.2.2
      have huv : u = v := hu_integral.trans hrec.symm
      change GreensCDRP.she_solution_value (Z ω) 1 s t x hst f v
      rw [huv.symm]
      exact hu
  obtain ⟨N, hN, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp heternal)
  exact ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hNzero,
    fun ω hω => not_not.mp (fun hn => hω (hN hn))⟩

/-- Almost every noise realization has a Busemann cocycle in the eternal domain
(`SHE`; source interface `KM-PLAN-MAIN-PROOFS`). -/
theorem busemann_eternal_domain_ae_provider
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
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, B ω ∈ busemannEternalDomain (Z ω) := by
  exact busemann_eternal_domain_ae_provider_of_deps
    busemann_anchored_spatial_growth_provider ι P W hW hrecall Z hZ B hB

end KPZErgodicity

end
