module

public import KPZErgodicity.Main.BackwardPolymer.MeshTelescope
public import KPZErgodicity.Main.BackwardPolymer.WindowConsistency
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannAnchoredSpatialGrowthError
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannAnchoredSpatialGrowth
public import GreensCDRP.Convergence.EvolutionIntegrals

@[expose] public section

open MeasureTheory Filter GreensCDRP
open scoped Topology ENNReal

namespace KPZErgodicity

private theorem measurable_snoc_terminal {n : ℕ} (y : ℝ) :
    Measurable (fun u : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) u y) := by
  apply Measurable.of_eval
  intro i
  exact Fin.lastCases (by simp) (fun j => by simpa using (measurable_pi_apply j)) i

private theorem window_grid_snoc {r t : ℝ} (hrt : r < t)
    (M : PathLaw r t) (y : ℝ)
    (hM : ∀ᵐ X ∂M.toMeasure, X ⟨t, hrt.le, le_rfl⟩ = y)
    (k : ℕ) (τ : Fin (k + 2) → Set.Icc r t)
    (ht : (τ (Fin.last (k + 1))).1 = t) :
    M.toMeasure.map (pathGrid τ) =
      (M.toMeasure.map (fun X (i : Fin (k + 1)) => X (τ i.castSucc))).map
        (fun u => Fin.snoc (α := fun _ => ℝ) u y) := by
  have hτ : τ (Fin.last (k + 1)) = ⟨t, hrt.le, le_rfl⟩ := Subtype.ext ht
  have heval : Measurable (fun X : GreensCDRP.Path r t =>
      fun i : Fin (k + 1) => X (τ i.castSucc)) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  -- Appending the fixed terminal value recovers the full evaluation map a.e.
  rw [Measure.map_map (measurable_snoc_terminal y) heval]
  apply Measure.map_congr
  filter_upwards [hM] with X hX
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [pathGrid, hτ] using hX
  · simp [pathGrid]

private theorem spatial_slopes_of_anchored_growth (b : ContinuousCocycle) (r lam : ℝ)
    (hgrowth : Tendsto (busemannAnchoredSpatialGrowthError b lam r)
      (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0))
    (hadd : ∀ x, b ((0, 0), (r, 0)) + b ((r, 0), (r, x)) = b ((0, 0), (r, x)))
    (l : Filter ℝ) (hne : ∀ᶠ x in l, x ≠ 0)
    (habs : Tendsto (fun x : ℝ => |x|) l atTop)
    (hinv : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) :
    Tendsto (fun x : ℝ => b ((r, 0), (r, x)) / x) l (𝓝 lam) := by
  -- Read the absolute error on the nonzero subtype and pass back to the given tail.
  let v : {x : ℝ // x ≠ 0} → ℝ := Subtype.val
  have hrange : Set.range v ∈ l := by
    rw [show Set.range v = {x : ℝ | x ≠ 0} from Subtype.range_coe_subtype]
    exact hne
  have htail : Tendsto v (comap v l) l := tendsto_comap
  have herror := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hgrowth.comp (tendsto_comap_iff.mpr (habs.comp htail)))
  have habserror : Tendsto (fun x : ℝ => |b ((0, 0), (r, x)) / x - lam|) l (𝓝 0) := by
    apply (tendsto_comap'_iff hrange).mp
    refine (show Tendsto _ _ (𝓝 (0 : ℝ)) from herror).congr' (Eventually.of_forall ?_)
    intro x
    dsimp [busemannAnchoredSpatialGrowthError, v, Function.comp_def]
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _)),
      div_sub' x.2, mul_comm (x : ℝ) lam, abs_div, div_eq_mul_inv, mul_comm]
  have hquot : Tendsto (fun x : ℝ => b ((0, 0), (r, x)) / x) l (𝓝 lam) :=
    tendsto_sub_nhds_zero_iff.mp ((tendsto_zero_iff_abs_tendsto_zero _).mpr habserror)
  -- By additivity the change of anchor is a constant divided by x.
  have hanchor : Tendsto (fun x : ℝ => b ((0, 0), (r, 0)) / x) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (b ((0, 0), (r, 0)))
  rw [← sub_zero lam]
  refine (hquot.sub hanchor).congr' (Eventually.of_forall fun x => ?_)
  dsimp
  rw [← sub_div, ← hadd x, add_sub_cancel_left]

private theorem window_partition_of_recovery
    (z : NormalizedGreenFunction) (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    {r t : ℝ} (hrt : r < t) (y : ℝ)
    (hpos : ∀ x, 0 < greenFunction z 1 r x t y hrt)
    (hrec : Integrable (signedRecoveryIntegrand z (b lam sig) r 0 r t y hrt) ∧
      Real.exp (b lam sig ((r, 0), (t, y))) =
        ∫ x, signedRecoveryIntegrand z (b lam sig) r 0 r t y hrt x) :
    measureToMeasurePartitionFunction z 1 r t hrt
        (backwardPolymerBoundaryMeasure b lam sig r) (Measure.dirac y) =
      ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (t, y)))) := by
  have hB : Measurable (fun x : ℝ => b lam sig ((r, 0), (r, x))) :=
    (b lam sig).continuous.measurable.comp (by fun_prop)
  have hG : Measurable (fun x => greenFunction z 1 r x t y hrt) :=
    measurable_segment_green z 1 r t hrt (fun x => x) (fun _ => y)
      measurable_id measurable_const
  -- Integrate out the terminal Dirac mass, then use recovery against the initial density.
  rw [measurePartition_dirac_terminal]
  change (∫⁻ x, ENNReal.ofReal (greenFunction z 1 r x t y hrt)
    ∂volume.withDensity (fun x => ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (r, x)))))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hB.exp.ennreal_ofReal hG.ennreal_ofReal,
    hrec.2, ofReal_integral_eq_lintegral_ofReal hrec.1]
  · apply lintegral_congr
    intro x
    change ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (r, x)))) *
        ENNReal.ofReal (greenFunction z 1 r x t y hrt) =
      ENNReal.ofReal (greenFunction z 1 r x t y hrt * Real.exp (b lam sig ((r, 0), (r, x))))
    rw [ENNReal.ofReal_mul (hpos x).le, mul_comm]
  · exact ae_of_all _ fun x => mul_nonneg (hpos x).le (Real.exp_pos _).le

private theorem measurable_cons_coordinates {k : ℕ} :
    Measurable (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  exact Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i

private theorem lintegral_cons_volume {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ u, f u ∂volume) = ∫⁻ x : ℝ, ∫⁻ w : Fin k → ℝ, f (Fin.cons x w) ∂volume ∂volume := by
  have hbase : Measure.pi (Fin.cons (volume : Measure ℝ) (fun _ : Fin k => volume)) =
      (volume : Measure (Fin (k + 1) → ℝ)) := by
    rw [volume_pi]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [lintegral_lintegral_swap (μ := volume) (ν := volume)
    (f := fun (x : ℝ) (w : Fin k → ℝ) => f (Fin.cons x w))
    (hf.comp measurable_cons_coordinates).aemeasurable, ← hbase]
  exact lintegral_prepend_coordinate volume (fun _ : Fin k => volume) f hf

/-- The companion endpoint-inclusive finite-dimensional density enters through `hgrid`.
The `hweight` calculation below cancels the recovered normalizer against the initial
boundary profile; this is the whole-grid form of the one-step transition ratio in
`sem-pol.a` (the recovery ratio at the window endpoint). -/
private theorem finite_window_grid
    (z : NormalizedGreenFunction) (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    {r t : ℝ} (hrt : r < t) (y : ℝ) (M : PathLaw r t)
    (hM : is_icm_dirac_polymer z r t hrt (backwardPolymerBoundaryMeasure b lam sig r) y M)
    (k : ℕ) (τ : Fin (k + 2) → Set.Icc r t) (hτ : StrictMono τ)
    (hr : (τ 0).1 = r) (ht : (τ (Fin.last (k + 1))).1 = t)
    (hgrid : ∃ hPair hdenPos hdenFinite hpartitionField hstep,
      M.toMeasure.map (pathGrid τ) = m2mFiniteDimLaw z 1 r t hrt
        (backwardPolymerBoundaryMeasure b lam sig r) (Measure.dirac y) hPair τ hτ hr ht
        hdenPos hdenFinite hpartitionField hstep)
    (hpartition : measureToMeasurePartitionFunction z 1 r t hrt
        (backwardPolymerBoundaryMeasure b lam sig r) (Measure.dirac y) =
      ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (t, y)))))
    (hadd : ∀ x, b lam sig ((r, 0), (t, y)) + b lam sig ((t, y), (r, x)) =
      b lam sig ((r, 0), (r, x)))
    (htel :
      let σ : Fin (k + 2) → Set.Iic t := fun i => ⟨(τ i).1, (τ i).2.2⟩
      have hσ : StrictMono σ := fun _ _ hij => hτ hij
      ∀ u : Fin (k + 1) → ℝ,
        backwardPolymerMeshDensity z b lam sig t y (k + 1) σ hσ u =
          (∏ i : Fin (k + 1), sheGreen z 1
            ⟨((τ i.castSucc).1, Fin.snoc (α := fun _ => ℝ) u y i.castSucc,
              (τ i.succ).1, Fin.snoc (α := fun _ => ℝ) u y i.succ),
              hτ Fin.castSucc_lt_succ⟩) *
          Real.exp (b lam sig ((t, y), ((τ 0).1, Fin.snoc (α := fun _ => ℝ) u y 0)))) :
    let σ : Fin (k + 2) → Set.Iic t := fun i => ⟨(τ i).1, (τ i).2.2⟩
    have hσ : StrictMono σ := fun _ _ hij => hτ hij
    M.toMeasure.map (pathGrid τ) =
      (volume.withDensity (fun u => ENNReal.ofReal
        (backwardPolymerMeshDensity z b lam sig t y (k + 1) σ hσ u))).map
        (fun u => Fin.snoc (α := fun _ => ℝ) u y) := by
  classical
  let μ := backwardPolymerBoundaryMeasure b lam sig r
  let : SigmaFinite μ := sigmaFinite_of_mem_icm_union_zero (Or.inl hM.1)
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (r, x))))
  have hF : Measurable F :=
    ((b lam sig).continuous.measurable.comp
      (show Measurable (fun x : ℝ => ((r, 0), (r, x))) by fun_prop)).exp.ennreal_ofReal
  let D := measureToMeasurePartitionFunction z 1 r t hrt μ (Measure.dirac y)
  let G : (Fin (k + 2) → ℝ) → ℝ := fun q => ∏ i : Fin (k + 1),
    greenFunction z 1 (τ i.castSucc).1 (q i.castSucc) (τ i.succ).1 (q i.succ)
      (hτ Fin.castSucc_lt_succ)
  have hG : Measurable G := Finset.measurable_prod _ fun _ _ =>
    measurable_segment_green z 1 _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)
  let appendY := fun u : Fin (k + 1) → ℝ => Fin.snoc (α := fun _ => ℝ) u y
  have hAppend : Measurable appendY := measurable_snoc_terminal y
  let σ : Fin (k + 2) → Set.Iic t := fun i => ⟨(τ i).1, (τ i).2.2⟩
  have hσ : StrictMono σ := fun _ _ hij => hτ hij
  let d := backwardPolymerMeshDensity z b lam sig t y (k + 1) σ hσ
  -- Recovery in the denominator and additivity turn the finite-mesh weight into the
  -- telescoped backward weight, with the same initial profile.
  have hweight (u : Fin (k + 1) → ℝ) :
      F (u 0) * (ENNReal.ofReal (G (appendY u)) / D) = ENNReal.ofReal (d u) := by
    have htel' : d u = G (appendY u) * Real.exp (b lam sig ((t, y), (r, u 0))) := by
      have hzero : appendY u 0 = u 0 := by
        simpa only [Fin.castSucc_zero] using
          (Fin.snoc_castSucc (α := fun _ : Fin (k + 2) => ℝ) y u (0 : Fin (k + 1)))
      have hu := htel u
      change d u = G (appendY u) * Real.exp (b lam sig ((t, y), ((τ 0).1, appendY u 0))) at hu
      rw [hr, hzero] at hu
      exact hu
    have hF' : F (u 0) = D * ENNReal.ofReal (Real.exp (b lam sig ((t, y), (r, u 0)))) := by
      dsimp only [F, D, μ]
      rw [hpartition, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hadd]
    have hD0 : D ≠ 0 := by
      rw [show D = _ from hpartition]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hDtop : D ≠ ∞ := by
      rw [show D = _ from hpartition]
      exact ENNReal.ofReal_ne_top
    rw [htel', ENNReal.ofReal_mul' (Real.exp_pos _).le, hF', div_eq_mul_inv]
    calc
      _ = (ENNReal.ofReal (G (appendY u)) *
          ENNReal.ofReal (Real.exp (b lam sig ((t, y), (r, u 0))))) * D * D⁻¹ := by ac_rfl
      _ = _ := ENNReal.mul_inv_cancel_right hD0 hDtop
  have hd : Measurable (fun u => ENNReal.ofReal (d u)) := by
    simp_rw [← hweight]
    exact (hF.comp (measurable_pi_apply 0)).mul ((hG.comp hAppend).ennreal_ofReal.div_const D)
  change M.toMeasure.map (pathGrid τ) =
    (volume.withDensity (fun u => ENNReal.ofReal (d u))).map appendY
  apply Measure.ext_of_lintegral
  intro H hH
  have heval : Measurable (pathGrid τ) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  -- Test the full grid on both sides and collapse the finite law's terminal Dirac mass.
  rw [lintegral_map hH heval, lintegral_map hH hAppend,
    lintegral_withDensity_eq_lintegral_mul _ hd
      (show Measurable (fun u => H (appendY u)) from hH.comp hAppend)]
  rw [m2m_grid_lintegral_local z 1 r t hrt μ (Measure.dirac y)
    hgrid.choose M τ hτ hr ht hgrid.choose_spec H hH]
  simp only [lintegral_dirac, Fin.cons_snoc_eq_snoc_cons]
  change (∫⁻ x, ∫⁻ w : Fin k → ℝ,
      (ENNReal.ofReal (G (appendY (Fin.cons x w))) / D) * H (appendY (Fin.cons x w))
        ∂volume ∂μ) = _
  -- Put the initial boundary weight back into the density against Lebesgue measure.
  let test := fun u => (ENNReal.ofReal (G (appendY u)) / D) * H (appendY u)
  have htest : Measurable test :=
    ((hG.comp hAppend).ennreal_ofReal.div_const D).mul (hH.comp hAppend)
  have hsection : Measurable (fun x : ℝ => ∫⁻ w : Fin k → ℝ, test (Fin.cons x w) ∂volume) :=
    (htest.comp measurable_cons_coordinates).lintegral_prod_right'
  change (∫⁻ x, ∫⁻ w : Fin k → ℝ, test (Fin.cons x w) ∂volume ∂volume.withDensity F) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hF hsection]
  change (∫⁻ x, F x * (∫⁻ w : Fin k → ℝ, test (Fin.cons x w) ∂volume) ∂volume) =
    ∫⁻ u, ENNReal.ofReal (d u) * H (appendY u) ∂volume
  rw [lintegral_cons_volume _ (show Measurable (fun u => ENNReal.ofReal (d u) * H (appendY u))
    from hd.mul (hH.comp hAppend))]
  apply lintegral_congr
  intro x
  have hw : Measurable (fun w : Fin k → ℝ => test (Fin.cons x w)) :=
    htest.comp (measurable_cons_coordinates.comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_const_mul _ hw]
  apply lintegral_congr
  intro w
  let u : Fin (k + 1) → ℝ := Fin.cons x w
  change F (u 0) * test u = ENNReal.ofReal (d u) * H (appendY u)
  calc
    _ = (F (u 0) * (ENNReal.ofReal (G (appendY u)) / D)) * H (appendY u) :=
      (mul_assoc _ _ _).symm
    _ = _ := by rw [hweight]

set_option linter.unusedVariables false in
/-- On one common event in `sem-pol.a`, each signed exponential Busemann boundary
gives a unique finite ICM–Dirac polymer, and each certified backward law restricts
to that same polymer on the window. The exponential boundary profile is admissible
by `bus:exp'`, and finite-window existence and uniqueness are the companion result
to `sem-pol.a`. This core assumes `busemann_anchored_spatial_growth_provider` from
`KM-PROVE-MAIN-SPATIAL-GROWTH`. -/
theorem backward_polymer_window_characterization_provider_of_deps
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
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (lam : ℝ) (sig : BusemannSign) (r t y : ℝ) (hrt : r < t),
        (∃! M : GreensCDRP.PathLaw r t,
          is_icm_dirac_polymer (Z ω) r t hrt
            (backwardPolymerBoundaryMeasure (B ω) lam sig r) y M) ∧
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          is_icm_dirac_polymer (Z ω) r t hrt
            (backwardPolymerBoundaryMeasure (B ω) lam sig r) y
            (backwardPolymerWindowLaw r t Q) := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨A, hAm, hAone, hA⟩ :=
    (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.2
  obtain ⟨F, hFm, hFone, hF⟩ := backwardPolymerBoundary_existsUnique_of_slopes ι P W hW Z hZ B
  have hbase := (isRnField_ae_positive _ P.1 W hW Z hZ).and
    (icm_dirac_polymer_finite_dim_law_ae_provider P.1 W hW Z hZ)
  -- Work on one completed event for recovery, growth, finite polymers and all meshes.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let Pc := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure Pc := ⟨measure_univ (μ := P.1)⟩
  have hAae : ∀ᵐ ω ∂Pc, ω ∈ A := (mem_ae_iff_prob_eq_one hAm).2 hAone
  have hFae : ∀ᵐ ω ∂Pc, ω ∈ F := (mem_ae_iff_prob_eq_one hFm).2 hFone
  have hgood := hAae.and (hFae.and (hbase.and
    ((h_busemann_anchored_spatial_growth_provider ι P W hW hrecall Z hZ B hB).and
      (backwardPolymer_meshDensity_telescope_ae P.1 W Z B hB))))
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hNzero, ?_⟩
  intro ω hω lam sig r t y hrt
  obtain ⟨hωA, hωF, ⟨hpos, hgrid⟩, hgrowth, htel⟩ :=
    not_not.mp (fun hbad => hω (hNsub hbad))
  have hadd := (hA ω hωA).2.2.1 lam sig
  -- The two spatial slopes give an admissible boundary and the unique finite law.
  have hslope := spatial_slopes_of_anchored_growth (B ω lam sig) r lam
    (hgrowth r lam sig) (hadd 0 0 r 0 r)
  have hbot := hslope atBot (eventually_ne_atBot 0) tendsto_abs_atBot_atTop
    (tendsto_id.inv_tendsto_atBot)
  have htop := hslope atTop (eventually_ne_atTop 0) tendsto_abs_atTop_atTop tendsto_inv_atTop_zero
  have hfinite := hF ω hωF lam sig r t y hrt lam lam hbot htop
  refine ⟨hfinite, ?_⟩
  intro Q hQ
  obtain ⟨M, hM, _⟩ := hfinite
  have hrec := (hA ω hωA).2.2.2.2 r t r 0 y lam sig hrt
  have hpartition := window_partition_of_recovery (Z ω) (B ω) lam sig hrt y
    (fun x => segment_green_pos _ _ _ _ _ _ hrt (hpos r x t y 1 hrt.le)) ⟨hrec.1, hrec.2.2⟩
  -- The full sorted grids determine each law on the continuous closed window.
  have hwindow : M = backwardPolymerWindowLaw r t Q := by
    apply ProbabilityMeasure.toMeasure_injective
    apply window_law_eq_of_sorted_grids hrt
    intro k τ hτ hr ht
    have hQgrid := backwardPolymer_window_mesh (Z ω) (B ω) lam sig r t y Q hQ (k + 1) τ hτ ht
    have hQend := backwardPolymer_window_endpoint (Z ω) (B ω) lam sig r t y hrt.le Q hQ
    change M.toMeasure.map (pathGrid τ) =
      (backwardPolymerWindowLaw r t Q).toMeasure.map (pathGrid τ)
    rw [window_grid_snoc hrt _ y hQend k τ ht, hQgrid]
    exact finite_window_grid (Z ω) (B ω) lam sig hrt y M hM k τ hτ hr ht
      (hgrid r t hrt ⟨_, hM.1⟩ y M hM k τ hτ hr ht) hpartition (hadd r 0 t y r)
      (htel lam sig t y (k + 1) (fun i => ⟨(τ i).1, (τ i).2.2⟩)
        (fun _ _ hij => hτ hij) ht)
  exact hwindow ▸ hM

/-- Provider interface for `sem-pol.a` (KM-PROVE-MAIN-WINDOW). -/
theorem backward_polymer_window_characterization_provider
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
      ∀ (lam : ℝ) (sig : BusemannSign) (r t y : ℝ) (hrt : r < t),
        (∃! M : GreensCDRP.PathLaw r t,
          is_icm_dirac_polymer (Z ω) r t hrt
            (backwardPolymerBoundaryMeasure (B ω) lam sig r) y M) ∧
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          is_icm_dirac_polymer (Z ω) r t hrt
            (backwardPolymerBoundaryMeasure (B ω) lam sig r) y
            (backwardPolymerWindowLaw r t Q) := by
  exact backward_polymer_window_characterization_provider_of_deps
    busemann_anchored_spatial_growth_provider ι P W hW hrecall Z hZ B hB

end KPZErgodicity
