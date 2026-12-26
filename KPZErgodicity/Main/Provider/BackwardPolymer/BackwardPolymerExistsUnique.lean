module

public import KPZErgodicity.Main.BackwardPolymer.ContinuousWindowGluing
public import KPZErgodicity.Main.BackwardPolymer.WindowConsistency
public import KPZErgodicity.Main.BackwardPolymer.WindowHolder
public import KPZErgodicity.Main.BackwardPolymer.MeshTelescope
public import KPZErgodicity.Main.BackwardPolymer.Uniqueness
public import KPZErgodicity.Main.Provider.BackwardPolymer.BackwardPolymerWindowCharacterization
public import GreensCDRP.Convergence.EvolutionIntegrals

@[expose] public section

open MeasureTheory GreensCDRP
open scoped ENNReal NNReal

namespace KPZErgodicity

private theorem measurable_backward_window (r t : ℝ) : Measurable (backwardPolymerWindow r t) :=
  (ContinuousMap.continuous_precomp ⟨_, continuous_subtype_val.subtype_mk _⟩).measurable

-- Select the unique finite-window laws and glue their compatible restrictions.
private theorem exists_window_family
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (t y : ℝ)
    (hex : ∀ (r : ℝ) (hr : r < t), ∃! M : GreensCDRP.PathLaw r t,
      is_icm_dirac_polymer z r t hr (backwardPolymerBoundaryMeasure b lam sig r) y M)
    (hcons : ∀ (r s : ℝ) (hrs : r ≤ s) (hst : s < t),
      backwardPolymerBoundaryMeasure b lam sig r ∈ GreensCDRP.icm →
      backwardPolymerBoundaryMeasure b lam sig s ∈ GreensCDRP.icm →
      ∀ (Mr : GreensCDRP.PathLaw r t) (Ms : GreensCDRP.PathLaw s t),
        is_icm_dirac_polymer z r t (hrs.trans_lt hst)
          (backwardPolymerBoundaryMeasure b lam sig r) y Mr →
        is_icm_dirac_polymer z s t hst (backwardPolymerBoundaryMeasure b lam sig s) y Ms →
        Mr.toMeasure.map (GreensCDRP.restrictPath hrs le_rfl) = Ms.toMeasure) :
    ∃ Q : BackwardPolymerLaw t, ∀ (r : ℝ) (hr : r < t),
      is_icm_dirac_polymer z r t hr (backwardPolymerBoundaryMeasure b lam sig r) y
        (backwardPolymerWindowLaw r t Q) := by
  classical
  let L : ∀ r : ℝ, r < t → GreensCDRP.PathLaw r t := fun r hr => (hex r hr).exists.choose
  have hL (r : ℝ) (hr : r < t) :
      is_icm_dirac_polymer z r t hr (backwardPolymerBoundaryMeasure b lam sig r) y
        (L r hr) := (hex r hr).exists.choose_spec
  have hLcons (r s : ℝ) (hr : r < t) (hs : s < t) (hrs : r ≤ s) :
      Measure.map (GreensCDRP.restrictPath hrs le_rfl) (L r hr).toMeasure =
        (L s hs).toMeasure :=
    hcons r s hrs hs (hL r hr).1 (hL s hs).1 (L r hr) (L s hs) (hL r hr) (hL s hs)
  obtain ⟨Q, hQ, _⟩ := existsUnique_backwardPolymerLaw_of_consistent_windows t L hLcons
  refine ⟨Q, ?_⟩
  intro r hr
  rw [hQ r hr]
  exact hL r hr

-- Transfer the finite-window support event through the cofinal exhaustion.
private theorem holder_of_windows
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (t y : ℝ) (Q : BackwardPolymerLaw t)
    (hQ : ∀ (r : ℝ) (hr : r < t),
      is_icm_dirac_polymer z r t hr (backwardPolymerBoundaryMeasure b lam sig r) y
        (backwardPolymerWindowLaw r t Q))
    (hholder : ∀ (r : ℝ) (hr : r < t) (f : ↥GreensCDRP.icm) (M : GreensCDRP.PathLaw r t),
      is_icm_dirac_polymer z r t hr f.1 y M →
      ∀ η : ℝ, η ∈ Set.Ioo 0 (1 / 2) →
        M.toMeasure {X | GreensCDRP.pathHolderSeminorm η X < ⊤} = 1)
    (α : ℝ≥0) (ha : 0 < α) (hb : α < 1 / 2) :
    ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X := by
  apply backwardPolymer_window_holder_support t α Q ha hb
  intro r hr
  exact hholder r hr ⟨_, (hQ r hr).1⟩ _ (hQ r hr) α
    ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

-- The endpoint support of one finite window transfers to the glued law.
private theorem endpoint_of_windows
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (t y : ℝ) (Q : BackwardPolymerLaw t)
    (hQ : ∀ (r : ℝ) (hr : r < t),
      is_icm_dirac_polymer z r t hr (backwardPolymerBoundaryMeasure b lam sig r) y
        (backwardPolymerWindowLaw r t Q))
    (hterminal : ∀ (r : ℝ) (hr : r < t) (f : ↥GreensCDRP.icm)
      (M : GreensCDRP.PathLaw r t), is_icm_dirac_polymer z r t hr f.1 y M →
      M.toMeasure {X | X ⟨t, hr.le, le_rfl⟩ = y} = 1) :
    ∀ᵐ X ∂Q.toMeasure, X ⟨t, le_rfl⟩ = y := by
  let r := t - 1
  have hr : r < t := sub_lt_self t zero_lt_one
  have hm : MeasurableSet {X : GreensCDRP.Path r t | X ⟨t, hr.le, le_rfl⟩ = y} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  have h := (mem_ae_iff_prob_eq_one hm).mpr
    (hterminal r hr ⟨_, (hQ r hr).1⟩ _ (hQ r hr))
  change ∀ᵐ X ∂(backwardPolymerWindowLaw r t Q).toMeasure,
    X ⟨t, hr.le, le_rfl⟩ = y at h
  rw [backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map,
    ae_map_iff (measurable_backward_window r t).aemeasurable hm] at h
  exact h

-- Integrate out the terminal Dirac coordinate and insert the initial density.
private theorem map_init_of_boundary_density {k : ℕ} (y : ℝ)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) [SigmaFinite (volume.withDensity F)]
    (g : (Fin (k + 2) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ((Measure.pi (fun i : Fin (k + 2) =>
        Fin.cases (volume.withDensity F) (fun j : Fin (k + 1) =>
          Fin.lastCases (Measure.dirac y) (fun _ : Fin k => volume) j) i)).withDensity g).map
        Fin.init =
      volume.withDensity (fun u : Fin (k + 1) → ℝ => F (u 0) * g (Fin.snoc u y)) := by
  classical
  have hinit : Measurable (Fin.init : (Fin (k + 2) → ℝ) → (Fin (k + 1) → ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.castSucc
  have hsnoc : Measurable (fun u : Fin (k + 1) → ℝ => Fin.snoc (α := fun _ => ℝ) u y) := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (measurable_const (a := y))
    · simpa only [Fin.snoc_castSucc] using (measurable_pi_apply j)
  ext S hS
  rw [Measure.map_apply hinit hS, withDensity_apply _ (hinit hS), withDensity_apply _ hS,
    ← lintegral_indicator (hinit hS), ← lintegral_indicator hS,
    lintegral_one_sided_endpoint_pi _ _ _ (hg.indicator (hinit hS))]
  simp only [lintegral_dirac]
  -- Split the first Lebesgue coordinate of the target integral.
  let K : (Fin (k + 1) → ℝ) → ℝ≥0∞ := S.indicator (fun u => g (Fin.snoc u y))
  have hK : Measurable K := (hg.comp hsnoc).indicator hS
  simp_rw [Set.indicator_mul_right]
  change (∫⁻ x, ∫⁻ u : Fin k → ℝ,
      (Fin.init ⁻¹' S).indicator g (Fin.cons x (Fin.snoc u y)) ∂volume
        ∂volume.withDensity F) =
    ∫⁻ u, F (u 0) * K u ∂(volume : Measure (Fin (k + 1) → ℝ))
  rw [show (volume : Measure (Fin (k + 1) → ℝ)) = _ from volume_pi]
  have hbase : (fun _ : Fin (k + 1) => (volume : Measure ℝ)) =
      Fin.cons volume (fun _ : Fin k => volume) := by
    funext i
    exact Fin.cases (by rfl) (fun _ => by rfl) i
  have hweighted : Measurable (fun u => F (u 0) * K u) :=
    (hF.comp (measurable_pi_apply 0)).mul hK
  rw [hbase, lintegral_prepend_coordinate volume _ _ hweighted]
  -- The closed-grid tuple and the retained tuple differ only at the pin.
  have hsnoc_cons (x : ℝ) (u : Fin k → ℝ) :
      Fin.cons x (Fin.snoc u y) = Fin.snoc (α := fun _ => ℝ) (Fin.cons x u) y :=
    Fin.cons_snoc_eq_snoc_cons x u y
  have htest (x : ℝ) (u : Fin k → ℝ) :
      (Fin.init ⁻¹' S).indicator g (Fin.cons x (Fin.snoc u y)) = K (Fin.cons x u) := by
    rw [hsnoc_cons]
    simp only [K, Set.indicator, Set.mem_preimage, Fin.init_snoc]
  simp_rw [htest, Fin.cons_zero]
  -- Move the initial weight into the first-coordinate Lebesgue integral.
  have hcons : Measurable (fun p : ℝ × (Fin k → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (measurable_fst : Measurable fun p : ℝ × _ => p.1)
    · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
  rw [lintegral_lintegral_swap (μ := volume.withDensity F)
    (ν := (volume : Measure (Fin k → ℝ))) (f := fun x u => K (Fin.cons x u))
    (hK.comp hcons).aemeasurable]
  apply lintegral_congr
  intro u
  exact lintegral_withDensity_eq_lintegral_mul volume hF
    (hK.comp (hcons.comp (measurable_id.prodMk (measurable_const (a := u)))))

-- Recovery identifies the finite-window normalizer at the terminal pin.
private theorem partition_eq_exp (z : NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) {r t : ℝ} (hrt : r < t) (y : ℝ)
    (hpos : ∀ x, 0 < greenFunction z 1 r x t y hrt)
    (hrec : Integrable (signedRecoveryIntegrand z (b lam sig) r 0 r t y hrt) ∧
      Real.exp (b lam sig ((r, 0), (t, y))) =
        ∫ x, signedRecoveryIntegrand z (b lam sig) r 0 r t y hrt x) :
    measureToMeasurePartitionFunction z 1 r t hrt (backwardPolymerBoundaryMeasure b lam sig r)
      (Measure.dirac y) = ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (t, y)))) := by
  have hF : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (r, x))))) :=
    ((b lam sig).continuous.measurable.comp
      (show Measurable (fun x : ℝ => ((r, 0), (r, x))) by fun_prop)).exp.ennreal_ofReal
  have hG : Measurable (fun x => ENNReal.ofReal (greenFunction z 1 r x t y hrt)) :=
    (measurable_segment_green z 1 r t hrt id (fun _ => y)
      measurable_id measurable_const).ennreal_ofReal
  rw [GreensCDRP.measurePartition_dirac_terminal]
  change (∫⁻ x, ENNReal.ofReal (greenFunction z 1 r x t y hrt)
    ∂volume.withDensity (fun x => ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (r, x)))))) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume hF hG, hrec.2,
    ofReal_integral_eq_lintegral_ofReal hrec.1
      (ae_of_all _ fun x => mul_nonneg (hpos x).le (Real.exp_pos _).le)]
  exact lintegral_congr fun x => by
    change ENNReal.ofReal (Real.exp (b lam sig ((r, 0), (r, x)))) *
      ENNReal.ofReal (greenFunction z 1 r x t y hrt) =
        ENNReal.ofReal (greenFunction z 1 r x t y hrt * Real.exp (b lam sig ((r, 0), (r, x))))
    rw [mul_comm (greenFunction z 1 r x t y hrt), ENNReal.ofReal_mul (Real.exp_nonneg _)]

-- With no retained coordinates the mesh law is the unit mass on the empty tuple.
private theorem empty_backward_mesh (z : NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (t y : ℝ) (Q : BackwardPolymerLaw t)
    (τ : Fin (0 + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Q.toMeasure.map (fun (X : BackwardPolymerPath t) (i : Fin 0) => X (τ i.castSucc)) =
      volume.withDensity (fun u => ENNReal.ofReal
        (backwardPolymerMeshDensity z b lam sig t y 0 τ hτ u)) := by
  have heval : Measurable (fun (X : BackwardPolymerPath t) (i : Fin 0) => X (τ i.castSucc)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hdensity : (fun u => ENNReal.ofReal
      (backwardPolymerMeshDensity z b lam sig t y 0 τ hτ u)) = 1 := by
    funext u
    simp [backwardPolymerMeshDensity]
  rw [hdensity, withDensity_one]
  ext S hS
  rcases S.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · rw [h, measure_empty, measure_empty]
  · have h : S = Set.univ := Set.eq_univ_of_forall fun v => (Subsingleton.elim u v) ▸ hu
    rw [h, Measure.map_apply heval MeasurableSet.univ, Set.preimage_univ, measure_univ]
    exact (Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))).symm

set_option linter.unusedVariables false in
/-- On a common completed event, compatible finite polymers give the unique
backward polymer and its local Hölder support (`sem-pol.a`, `pi`). The finite-window
existence and Hölder inputs are the companion result cited at page:lm:sem-pol,
lines 4007–4010. For the printed transition ratio at lines 4008–4009, the
closed-mesh proof applies `map_init_of_boundary_density` to the companion
full-grid density, uses `partition_eq_exp` to recover its normalizer, then
uses the cocycle telescope to identify the whole-mesh product. Projecting off
the terminal Dirac coordinate is a Lean detail for closed meshes. This core
assumes `backward_polymer_window_characterization_provider` from
`KM-PROVE-MAIN-WINDOW`. -/
theorem backward_polymer_exists_unique_provider_of_deps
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
      ∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ),
        (∃! Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q) ∧
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          ∀ α : ℝ≥0, 0 < α → α < 1 / 2 →
            ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨A, hAm, hAone, hA⟩ :=
    h_backward_polymer_window_characterization_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨C, hCm, hCone, hC⟩ := backwardPolymer_window_consistency ι P W hW hrecall Z hZ B hB
  obtain ⟨R, hRm, hRone, hR⟩ :=
    (original_busemann_properties_provider ι P W hW hrecall Z hZ B hB).2.2.2
  have hfinite := (icm_dirac_polymer_finite_dim_law_ae_provider P.1 W hW Z hZ).and
    ((icm_dirac_polymer_terminal_ae_provider P.1 W hW Z hZ).and
      (icm_dirac_polymer_holder_ae_provider P.1 W hW Z hZ))
  have htelescope := backwardPolymer_meshDensity_telescope_ae P.1 W Z B hB
  -- Take the intersection before choosing the slope, sign, root, or windows.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let Pc := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure Pc := ⟨measure_univ (μ := P.1)⟩
  have hAae : ∀ᵐ ω ∂Pc, ω ∈ A := (mem_ae_iff_prob_eq_one hAm).mpr hAone
  have hCae : ∀ᵐ ω ∂Pc, ω ∈ C := (mem_ae_iff_prob_eq_one hCm).mpr hCone
  have hRae : ∀ᵐ ω ∂Pc, ω ∈ R := (mem_ae_iff_prob_eq_one hRm).mpr hRone
  have hall := hAae.and (hCae.and (hRae.and (hfinite.and htelescope)))
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hNzero, ?_⟩
  intro ω hω lam sig t y
  obtain ⟨hωA, hωC, hωR, ⟨hgrid, hterminal, hholder⟩, htel⟩ :=
    not_not.mp (fun hbad => hω (hNsub hbad))
  -- Select and glue the finite laws with the same Busemann boundary measure.
  obtain ⟨Q, hQ⟩ := exists_window_family (Z ω) (B ω) lam sig t y
    (fun r hr => (hA ω hωA lam sig r t y hr).1) (fun r s hrs hst => hC ω hωC lam sig r s t y hrs hst)
  have hPolymer : is_backward_polymer (Z ω) (B ω) lam sig t y Q := by
    refine ⟨endpoint_of_windows (Z ω) (B ω) lam sig t y Q hQ
      (fun r hr f M => hterminal r t hr f y M), ?_⟩
    intro n τ hτ ht
    cases n with
    | zero =>
      exact empty_backward_mesh (Z ω) (B ω) lam sig t y Q τ hτ
    | succ k =>
      -- Start the closed window at the first mesh time and use its full grid law.
      let r := (τ 0).1
      have hrt : r < t := by
        calc
          r < (τ (Fin.last (k + 1))).1 := hτ Fin.last_pos
          _ = t := ht
      let σ : Fin (k + 2) → Set.Icc r t := fun i => ⟨(τ i).1, hτ.monotone (Fin.zero_le i), (τ i).2⟩
      have hσ : StrictMono σ := fun _ _ hij => hτ hij
      let μ := backwardPolymerBoundaryMeasure (B ω) lam sig r
      let M := backwardPolymerWindowLaw r t Q
      have hM : is_icm_dirac_polymer (Z ω) r t hrt μ y M := hQ r hrt
      obtain ⟨_, _, _, hfield, _, hMgrid⟩ :=
        hgrid r t hrt ⟨μ, hM.1⟩ y M hM k σ hσ rfl ht
      have heval : Measurable (fun (X : GreensCDRP.Path r t) i => X (σ i)) :=
        Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
      have hinit : Measurable (Fin.init : (Fin (k + 2) → ℝ) → (Fin (k + 1) → ℝ)) :=
        Measurable.of_eval fun i => measurable_pi_apply i.castSucc
      have hwindow := measurable_backward_window r t
      have hevalQ :
          (fun (X : BackwardPolymerPath t) (i : Fin (k + 1)) => X (τ i.castSucc)) =
            Fin.init ∘ (fun (X : GreensCDRP.Path r t) i => X (σ i)) ∘ backwardPolymerWindow r t := rfl
      rw [hevalQ, ← Measure.map_map hinit (heval.comp hwindow), ← Measure.map_map heval hwindow]
      change (M.toMeasure.map (fun X i => X (σ i))).map Fin.init = _
      rw [hMgrid]
      let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (B ω lam sig ((r, 0), (r, x))))
      let G : (Fin (k + 2) → ℝ) → ℝ := fun q => ∏ i : Fin (k + 1),
        greenFunction (Z ω) 1 (σ i.castSucc).1 (q i.castSucc) (σ i.succ).1 (q i.succ)
          (hσ Fin.castSucc_lt_succ)
      let D := measureToMeasurePartitionFunction (Z ω) 1 r t hrt μ (Measure.dirac y)
      have hF : Measurable F := ((B ω lam sig).continuous.measurable.comp
        (show Measurable (fun x : ℝ => ((r, 0), (r, x))) by fun_prop)).exp.ennreal_ofReal
      have hG : Measurable G := Finset.measurable_prod _ fun _ _ =>
        measurable_segment_green (Z ω) 1 _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)
      let : SigmaFinite (volume.withDensity F) :=
        sigmaFinite_of_mem_icm_union_zero (Or.inl hM.1)
      -- Project off the terminal pin and transfer the initial weight to Lebesgue measure.
      change ((Measure.pi (fun i : Fin (k + 2) =>
        Fin.cases (volume.withDensity F) (fun j : Fin (k + 1) =>
          Fin.lastCases (Measure.dirac y) (fun _ : Fin k => volume) j) i)).withDensity
          (fun q => ENNReal.ofReal (G q) / D)).map Fin.init = _
      rw [map_init_of_boundary_density y F hF _ (hG.ennreal_ofReal.div_const D)]
      have hrec := (hR ω hωR).2.2.2.2 r t r 0 y lam sig hrt
      have hden : D = ENNReal.ofReal (Real.exp (B ω lam sig ((r, 0), (t, y)))) :=
        partition_eq_exp (Z ω) (B ω) lam sig hrt y
          (fun x => segment_green_pos _ _ _ _ _ _ hrt (hfield x y)) ⟨hrec.1, hrec.2.2⟩
      -- Recovery and cocycle additivity give the same density as the backward telescope.
      congr 1
      funext u
      have hadd := (hR ω hωR).2.2.1 lam sig r 0 t y r (u 0)
      have hexp : Real.exp (B ω lam sig ((r, 0), (r, u 0))) /
          Real.exp (B ω lam sig ((r, 0), (t, y))) =
          Real.exp (B ω lam sig ((t, y), (r, u 0))) := by
        rw [← hadd, Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
      have hmesh : backwardPolymerMeshDensity (Z ω) (B ω) lam sig t y (k + 1) τ hτ u =
          G (Fin.snoc u y) * Real.exp (B ω lam sig ((t, y), (r, u 0))) := by
        have h := htel lam sig t y (k + 1) τ hτ ht u
        rw [Fin.snoc_apply_zero] at h
        exact h
      change ENNReal.ofReal (Real.exp (B ω lam sig ((r, 0), (r, u 0)))) *
        (ENNReal.ofReal (G (Fin.snoc u y)) / D) = _
      rw [hden, hmesh, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      rw [← mul_div_assoc, mul_comm (Real.exp (B ω lam sig ((r, 0), (r, u 0))))
        (G (Fin.snoc u y)), mul_div_assoc, hexp]
  -- Mesh determination gives uniqueness and identifies every certified law with Q.
  refine ⟨⟨Q, hPolymer, fun Q' hQ' =>
    backwardPolymer_unique (Z ω) (B ω) lam sig t y Q' Q hQ' hPolymer⟩, ?_⟩
  intro Q' hQ' α hα hα'
  rw [backwardPolymer_unique (Z ω) (B ω) lam sig t y Q' Q hQ' hPolymer]
  -- On the cofinal finite windows the companion Hölder property holds a.s.
  exact holder_of_windows (Z ω) (B ω) lam sig t y Q hQ
    (fun r hr f M => hholder r t hr f y M) α hα hα'

/-- On one common completed event, every backward polymer is the unique law
obtained from compatible finite windows and has local Hölder support
(`sem-pol.a`, KM-PROVE-MAIN-BACKWARD-EXISTS). -/
theorem backward_polymer_exists_unique_provider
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
      ∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ),
        (∃! Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q) ∧
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          ∀ α : ℝ≥0, 0 < α → α < 1 / 2 →
            ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X := by
  exact backward_polymer_exists_unique_provider_of_deps
    backward_polymer_window_characterization_provider ι P W hW hrecall Z hZ B hB

end KPZErgodicity
