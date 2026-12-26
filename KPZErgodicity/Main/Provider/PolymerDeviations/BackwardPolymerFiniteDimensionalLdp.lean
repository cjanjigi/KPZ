module

public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerFiniteDimensionalLdp
public import KPZErgodicity.Main.BackwardPolymer.MeshTelescope
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import KPZErgodicity.Main.Provider.PolymerDeviations.BackwardPolymerFiniteDimensionalLdpAux

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

private theorem deviationMesh_strictMono {t : ℝ} {k : ℕ} (τ : PolymerDeviationMesh k)
    (r : PolymerDeviationScale t k τ) (hrt : ∀ i : Fin k, τ.1 i.succ * r.1 < t) :
    StrictMono (Fin.snoc (α := fun _ => Set.Iic t)
      (fun i : Fin k => ⟨τ.1 i.rev.succ * r.1, r.2.2 i.rev⟩) ⟨t, le_rfl⟩) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    exact hrt i.rev
  | cast j =>
    have hi : i ≠ Fin.last k := ne_of_lt (hij.trans (Fin.castSucc_lt_last j))
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    have hrev : j.rev.succ < i.rev.succ :=
      Fin.succ_lt_succ_iff.mpr (Fin.rev_lt_rev.mpr (Fin.castSucc_lt_castSucc_iff.mp hij))
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact mul_lt_mul_of_neg_right (τ.2.2 hrev) r.2.1

private theorem polymerDeviationLaw_apply_eq_meshDensity
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (lam : ℝ) (sig : BusemannSign) (t y : ℝ) (k : ℕ) (τ : PolymerDeviationMesh k)
    (r : PolymerDeviationScale t k τ) (Q : BackwardPolymerLaw t)
    (hQ : is_backward_polymer z b lam sig t y Q)
    (hrt : ∀ i : Fin k, τ.1 i.succ * r.1 < t) :
    ∃ (s : Fin (k + 1) → Set.Iic t) (hs : StrictMono s),
      (s (Fin.last k)).1 = t ∧
      (∀ i : Fin k, (s i.castSucc).1 = τ.1 i.rev.succ * r.1) ∧
      (polymerDeviationLaw t k τ r Q).toMeasure =
        ENNReal.ofReal (|r.1| ^ k) • volume.withDensity
          (fun u => ENNReal.ofReal (backwardPolymerMeshDensity z b lam sig t y k s hs
            (fun i => r.1 * u i.rev))) := by
  -- Append the terminal time to the observations in increasing time order.
  let s : Fin (k + 1) → Set.Iic t := Fin.snoc (α := fun _ => Set.Iic t)
    (fun i : Fin k => ⟨τ.1 i.rev.succ * r.1, r.2.2 i.rev⟩) ⟨t, le_rfl⟩
  have hs : StrictMono s := deviationMesh_strictMono τ r hrt
  have hlast : (s (Fin.last k)).1 = t := by simp [s]
  have hsval (i : Fin k) : s i.castSucc = ⟨τ.1 i.rev.succ * r.1, r.2.2 i.rev⟩ :=
    Fin.snoc_castSucc _ _ _
  refine ⟨s, hs, hlast, fun i => congrArg Subtype.val (hsval i), ?_⟩
  -- Identify the velocity projection as a measurable change of coordinates after evaluation.
  let f (X : BackwardPolymerPath t) (i : Fin k) := X (s i.castSucc)
  have hf : Measurable f := Measurable.of_eval fun i => ContinuousMap.measurable_eval (s i.castSucc)
  have hr : r.1 ≠ 0 := ne_of_lt r.2.1
  let p := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) Fin.revPerm
  let d := MeasurableEquiv.smul₀ (r.1⁻¹) (inv_ne_zero hr) (α := Fin k → ℝ)
  let e := p.trans d
  have hp (u : Fin k → ℝ) (i : Fin k) : p u i = u i.rev := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (@Fin.revPerm k)
      (β := fun _ => ℝ) u i.rev
    change p u i.rev.rev = u i.rev at h
    rwa [Fin.rev_rev] at h
  have he (u : Fin k → ℝ) (i : Fin k) : e u i = u i.rev / r.1 := by
    change r.1⁻¹ * p u i = _
    rw [hp, div_eq_inv_mul]
  have hei (u : Fin k → ℝ) (i : Fin k) : e.symm u i = r.1 * u i.rev := by
    change p.symm (d.symm u) i = _
    have hp' : p.symm (d.symm u) i = d.symm u i.rev := by
      simpa only [Fin.rev_rev, MeasurableEquiv.apply_symm_apply] using
        (hp (p.symm (d.symm u)) i.rev).symm
    rw [hp', show d.symm = MeasurableEquiv.smul₀ r.1 hr by simp [d]]
    rfl
  have hproj : polymerDeviationVector t k τ r = e ∘ f := by
    funext X i
    change _ = e (f X) i
    rw [he]
    simp only [polymerDeviationVector, f, hsval, Fin.rev_rev]
  -- Apply the mesh characterization for this very law Q.
  have hmap := hQ.2 k s hs hlast
  change Q.toMeasure.map f = _ at hmap
  ext A hA
  rw [polymerDeviationLaw, ProbabilityMeasure.toMeasure_map,
    hproj, ← Measure.map_map e.measurable hf, hmap,
    e.map_apply, withDensity_apply _ (e.measurable hA), Measure.smul_apply,
    withDensity_apply _ hA, smul_eq_mul]
  -- Reversal preserves volume, and division by r multiplies its pushforward by |r|^k.
  have hvol : Measure.map e volume = ENNReal.ofReal (|r.1| ^ k) • volume := by
    change Measure.map (d ∘ p) volume = _
    rw [← Measure.map_map d.measurable p.measurable,
      (volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) Fin.revPerm).map_eq]
    change Measure.map (r.1⁻¹ • · : (Fin k → ℝ) → Fin k → ℝ) volume = _
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hr)]
    simp [Module.finrank_fintype_fun_eq_card, abs_pow]
  -- Transform the restricted integral and substitute the inverse coordinates.
  have hchange := lintegral_map_equiv
    (μ := (volume : Measure (Fin k → ℝ)).restrict (e ⁻¹' A))
    (fun u => ENNReal.ofReal (backwardPolymerMeshDensity z b lam sig t y k s hs (e.symm u))) e
  rw [← e.restrict_map, hvol, Measure.restrict_smul, lintegral_smul_measure] at hchange
  simp only [MeasurableEquiv.symm_apply_apply, smul_eq_mul] at hchange
  have heifun (u : Fin k → ℝ) : e.symm u = fun i => r.1 * u i.rev := funext (hei u)
  simpa only [heifun] using hchange.symm

/-- The density identity in Q-LDP expresses the scaled mesh law by the Green
product and its single Busemann factor. It uses the same terminal point and sign
as the path law in the mesh characterization. -/
private theorem polymerDeviationLaw_eq_telescope_ae
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∀ (t y lam : ℝ) (sig : BusemannSign) (k : ℕ) (τ : PolymerDeviationMesh k)
        (r : PolymerDeviationScale t k τ) (Q : BackwardPolymerLaw t),
        is_backward_polymer (Z ω) (B ω) lam sig t y Q →
        (∀ i : Fin k, τ.1 i.succ * r.1 < t) →
        ∃ (s : Fin (k + 1) → Set.Iic t) (hs : StrictMono s),
          (s (Fin.last k)).1 = t ∧
          (∀ i : Fin k, (s i.castSucc).1 = τ.1 i.rev.succ * r.1) ∧
          (polymerDeviationLaw t k τ r Q).toMeasure =
            ENNReal.ofReal (|r.1| ^ k) • volume.withDensity
                (fun u =>
                  let x := Fin.snoc (α := fun _ => ℝ) (fun i : Fin k => r.1 * u i.rev) y
                  ENNReal.ofReal ((∏ i : Fin k, GreensCDRP.sheGreen (Z ω) 1
                    ⟨((s i.castSucc).1, x i.castSucc, (s i.succ).1, x i.succ),
                      hs (Fin.castSucc_lt_succ (i := i))⟩) *
                    Real.exp (B ω lam sig ((t, y), ((s 0).1, x 0))))) := by
  filter_upwards [backwardPolymer_meshDensity_telescope_ae P W Z B hB] with ω hω
  intro t y lam sig k τ r Q hQ hrt
  obtain ⟨s, hs, hlast, htimes, hdensity⟩ :=
    polymerDeviationLaw_apply_eq_meshDensity (Z ω) (B ω) lam sig t y k τ r Q hQ hrt
  -- Cancel the interior Busemann factors using the accepted mesh telescope.
  refine ⟨s, hs, hlast, htimes, ?_⟩
  rw [hdensity]
  simp_rw [hω lam sig t y k s hs hlast]

private theorem deviationMesh_sum_differences {k : ℕ} (f : Fin (k + 1) → ℝ) :
    (∑ i : Fin k, (f i.succ - f i.castSucc)) = f (Fin.last k) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  linarith

/-- Expanding the squares in the rate in Q-LDP gives the sum of Green costs,
the Busemann drift at the earliest point, and the normalization cost. -/
private theorem polymerDeviationRate_eq_sum_cost
    (k : ℕ) (τ : PolymerDeviationMesh k) (lam : ℝ) (u : Fin k → ℝ) :
    let v := Fin.cons (α := fun _ => ℝ) 0 u
    polymerDeviationRate k τ lam u =
      (∑ i : Fin k, (v i.succ - v i.castSucc) ^ 2 /
        (2 * (τ.1 i.succ - τ.1 i.castSucc))) +
        lam * v (Fin.last k) + lam ^ 2 / 2 * τ.1 (Fin.last k) := by
  let v := Fin.cons (α := fun _ => ℝ) 0 u
  -- Each gap is positive. Expand the square before summing the differences.
  have hedge (i : Fin k) :
      (1 / 2 : ℝ) * (((v i.succ - v i.castSucc) /
        (τ.1 i.succ - τ.1 i.castSucc) + lam) ^ 2 * (τ.1 i.succ - τ.1 i.castSucc)) =
        (v i.succ - v i.castSucc) ^ 2 / (2 * (τ.1 i.succ - τ.1 i.castSucc)) +
          lam * (v i.succ - v i.castSucc) + lam ^ 2 / 2 * (τ.1 i.succ - τ.1 i.castSucc) := by
    have hgap := sub_pos.mpr (τ.2.2 (Fin.castSucc_lt_succ (i := i)))
    field_simp [hgap.ne']
    ring
  change polymerDeviationRate k τ lam u = _
  unfold polymerDeviationRate
  rw [Finset.mul_sum]
  change (∑ i : Fin k, (1 / 2 : ℝ) * (((v i.succ - v i.castSucc) /
    (τ.1 i.succ - τ.1 i.castSucc) + lam) ^ 2 * (τ.1 i.succ - τ.1 i.castSucc))) = _
  simp_rw [hedge, Finset.sum_add_distrib, ← Finset.mul_sum, deviationMesh_sum_differences,
    τ.2.1, sub_zero]
  rw [show v 0 = 0 from Fin.cons_zero _ _, sub_zero]

/-- The scaled log density on every bounded velocity box has the rate in Q-LDP.
The signed Busemann normalization cancels the sum of the Green time terms. -/
private theorem polymerDeviationLaw_compact_log_density_ae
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
      ∀ (t y lam : ℝ) (sig : BusemannSign) (k : ℕ), 0 < k →
        ∀ (τ : PolymerDeviationMesh k) (Q : BackwardPolymerLaw t),
          is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          ∀ (C eps : ℝ), 0 < C → 0 < eps →
            ∀ᶠ r in polymerDeviationScaleFilter t k τ,
              ∃ d : (Fin k → ℝ) → ℝ, (∀ u, 0 < d u) ∧
                (polymerDeviationLaw t k τ r Q).toMeasure =
                  volume.withDensity (fun u => ENNReal.ofReal (d u)) ∧
                ∀ u : Fin k → ℝ, (∀ i, |u i| ≤ C) →
                  |Real.log (d u) / |r.1| + polymerDeviationRate k τ lam u| ≤ eps := by
  let : IsProbabilityMeasure P.1 := P.2.1
  have hgreen : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∃ hpos : green_positive (Z ω),
        Tendsto (greenExpandingBoxError ⟨Z ω, hpos⟩ 1) atTop (𝓝 0) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact (green_shape_provider P.1 W hW Z hZ).mono fun _ ⟨hpos, h⟩ => ⟨hpos, h 1 one_pos⟩
  filter_upwards [hgreen, backwardPolymer_cocycle_exponent_ae ι P W hW hrecall Z hZ B hB,
    polymerDeviationLaw_eq_telescope_ae P.1 W Z B hB] with ω ⟨hpos, hshape⟩ hc htelescope
  intro t y lam sig k hk τ Q hQ C eps hC heps
  let z : PositiveGreenFunction := ⟨Z ω, hpos⟩
  let Δ (i : Fin k) := τ.1 i.succ - τ.1 i.castSucc
  let a (r : PolymerDeviationScale t k τ) := |r.1|
  have hscale : Tendsto (fun r : PolymerDeviationScale t k τ => r.1)
      (polymerDeviationScaleFilter t k τ) atBot := tendsto_comap
  have haTop : Tendsto a (polymerDeviationScaleFilter t k τ) atTop :=
    tendsto_abs_atBot_atTop.comp hscale
  have htimes : ∀ᶠ r in polymerDeviationScaleFilter t k τ, ∀ i : Fin k, τ.1 i.succ * r.1 < t := by
    apply eventually_all.2
    intro i
    have htau : 0 < τ.1 i.succ := by simpa only [τ.2.1] using τ.2.2 (Fin.succ_pos i)
    exact (hscale.const_mul_atBot htau).eventually (eventually_lt_atBot t)
  -- Apply the Green shape to every gap, allowing the terminal offsets at the first gap.
  let t' (i : Fin k) := if i.castSucc = 0 then t else 0
  let y' (i : Fin k) := if i.castSucc = 0 then y else 0
  let η := eps / (3 * (k : ℝ))
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  choose L _hL hEdge using fun i : Fin k => green_log_cost_on_velocity_box z hshape
    (τ.1 i.succ) (τ.1 i.castSucc) (t' i) (y' i) C η
    (τ.2.2 (Fin.castSucc_lt_succ (i := i))) (by dsimp [η]; positivity)
  have hLarge : ∀ᶠ r in polymerDeviationScaleFilter t k τ, ∀ i, L i ≤ a r :=
    eventually_all.2 fun i => haTop.eventually (eventually_ge_atTop (L i))
  -- Rescale the anchored Busemann exponent at the earliest sampled time.
  let T := τ.1 (Fin.last k)
  have hT : 0 < T := by
    have hlast : (0 : Fin (k + 1)) < Fin.last k := Fin.val_fin_lt.mpr hk
    have ht := τ.2.2 hlast
    rwa [τ.2.1] at ht
  let K := max (1 + |t| + |y|) (C / T)
  have htK : t ∈ Set.Icc (-K) K := abs_le.mp (by dsimp [K]; linarith [le_max_left (1 + |t| + |y|) (C / T), abs_nonneg y])
  have hyK : y ∈ Set.Icc (-K) K := abs_le.mp (by dsimp [K]; linarith [le_max_left (1 + |t| + |y|) (C / T), abs_nonneg t])
  have hK : 0 < K := (by positivity : 0 < 1 + |t| + |y|).trans_le (le_max_left _ _)
  obtain ⟨M, _, hCocycle⟩ := hc lam sig K (eps / (3 * T)) hK (by positivity)
  have hlargeC := (haTop.atTop_mul_const hT).eventually (eventually_ge_atTop M)
  -- The Jacobian logarithm is sublinear at speed |r|.
  have hJac : Tendsto (fun r => (k : ℝ) * (Real.log (a r) / a r))
      (polymerDeviationScaleFilter t k τ) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp haTop).const_mul (k : ℝ)
  have hsmallJac := hJac.eventually (Metric.ball_mem_nhds _ (show 0 < eps / 3 by positivity))
  filter_upwards [htimes, hLarge, hlargeC, hsmallJac] with r hrt hrL hrM hrJac
  have ha : 0 < a r := abs_pos.mpr (ne_of_lt r.2.1)
  have hr_eq : r.1 = -(a r) := by dsimp [a]; rw [abs_of_neg r.2.1, neg_neg]
  obtain ⟨s, hs, hlast, hsample, hm⟩ := htelescope t y lam sig k τ r Q hQ hrt
  let x (u : Fin k → ℝ) := Fin.snoc (α := fun _ => ℝ) (fun i : Fin k => r.1 * u i.rev) y
  let g (u : Fin k → ℝ) (i : Fin k) := GreensCDRP.sheGreen (Z ω) 1
    ⟨((s i.castSucc).1, x u i.castSucc, (s i.succ).1, x u i.succ),
      hs (Fin.castSucc_lt_succ (i := i))⟩
  let b (u : Fin k → ℝ) := B ω lam sig ((t, y), ((s 0).1, x u 0))
  let d (u : Fin k → ℝ) := (a r) ^ k * ((∏ i, g u i) * Real.exp (b u))
  have hg (u : Fin k → ℝ) (i : Fin k) : 0 < g u i := by
    have hp := tiltedVelocityIntegrand_pos z 0 _ _ (x u i.succ) (x u i.castSucc)
      (hs (Fin.castSucc_lt_succ (i := i)))
    simp only [tiltedVelocityIntegrand, zero_mul, Real.exp_zero, mul_one] at hp
    exact hp
  refine ⟨d, fun u => mul_pos (pow_pos ha _) (mul_pos (Finset.prod_pos fun i _ => hg u i)
    (Real.exp_pos _)), ?_, ?_⟩
  · rw [hm, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext u
    exact (ENNReal.ofReal_mul (pow_nonneg ha.le _)).symm
  intro u hu
  let v := Fin.cons (α := fun _ => ℝ) 0 u
  have hv (j : Fin (k + 1)) : |v j| ≤ C := by
    induction j using Fin.cases with
    | zero => simpa only [v, Fin.cons_zero, abs_zero] using hC.le
    | succ i => exact hu i
  have hsrev (j : Fin (k + 1)) :
      (s j.rev).1 = -(a r) * τ.1 j + if j = 0 then t else 0 := by
    induction j using Fin.cases with
    | zero => simp [Fin.rev_zero, hlast, τ.2.1]
    | succ i => rw [Fin.rev_succ, hsample, Fin.rev_rev, hr_eq, ite_eq_right (Fin.succ_ne_zero i),
        add_zero, mul_comm]
  have hxrev (j : Fin (k + 1)) :
      x u j.rev = -(a r) * v j + if j = 0 then y else 0 := by
    induction j using Fin.cases with
    | zero => simp [Fin.rev_zero, x, v]
    | succ i => simp only [Fin.rev_succ, x, Fin.snoc_castSucc, Fin.rev_rev, hr_eq, v,
        Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero i), add_zero]
  let q (i : Fin k) := (v i.succ - v i.castSucc) ^ 2 / (2 * Δ i)
  have hGreen (i : Fin k) : |Real.log (g u i.rev) / a r + (q i + Δ i / 24)| ≤ η := by
    have h := hs (Fin.castSucc_lt_succ (i := i.rev))
    rw [← Fin.rev_succ, ← Fin.rev_castSucc] at h
    have h' : -(a r) * τ.1 i.succ < -(a r) * τ.1 i.castSucc + t' i := by
      have hh := (show (s i.succ.rev).1 < (s i.castSucc.rev).1 from h)
      rwa [hsrev, hsrev, ite_eq_right (Fin.succ_ne_zero i), add_zero] at hh
    have he := hEdge i (a r) (hrL i) (v i.succ) (abs_le.mp (hv _))
      (v i.castSucc) (abs_le.mp (hv _)) h'
    have hgi : g u i.rev = GreensCDRP.sheGreen z.1 1
        ⟨(-(a r) * τ.1 i.succ, -(a r) * v i.succ,
          -(a r) * τ.1 i.castSucc + t' i, -(a r) * v i.castSucc + y' i), h'⟩ := by
      unfold g
      congr 1
      apply Subtype.ext
      simp only [← Fin.rev_succ, ← Fin.rev_castSucc, hsrev, hxrev, Fin.succ_ne_zero, ite_false,
        add_zero, t', y']
    rw [hgi]
    exact he
  -- Sum the Green errors in the source's backward order.
  have hgreenSum : |(∑ i, Real.log (g u i) / a r) + ∑ i, (q i + Δ i / 24)| ≤ eps / 3 := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i => Real.log (g u i) / a r), ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ i : Fin k, η := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hGreen i)
      _ = eps / 3 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, η]; field_simp
  let w := -v (Fin.last k) / T
  have hw : w ∈ Set.Icc (-K) K := by
    apply abs_le.mp
    rw [abs_div, abs_neg, abs_of_pos hT]
    exact (div_le_div_of_nonneg_right (hv _) hT.le).trans (le_max_right _ _)
  have hBuse := hCocycle (a r * T) hrM t htK y hyK w hw
  have hpoint : a r * T * w = -(a r) * v (Fin.last k) := by dsimp [w]; field_simp
  have hs0 : (s 0).1 = -(a r * T) := by
    simpa [Fin.rev_last, show Fin.last k ≠ 0 from Fin.ne_of_gt (Fin.val_fin_lt.mpr hk), T, neg_mul]
      using hsrev (Fin.last k)
  have hx0 : x u 0 = a r * T * w := by
    rw [hpoint]
    simpa [Fin.rev_last, show Fin.last k ≠ 0 from Fin.ne_of_gt (Fin.val_fin_lt.mpr hk)]
      using hxrev (Fin.last k)
  have hbScale : |b u / a r + (lam * v (Fin.last k) + T * (lam ^ 2 / 2 - 1 / 24))| ≤ eps / 3 := by
    have h := (div_le_div_of_nonneg_right hBuse ha.le)
    rw [show eps / (3 * T) * (a r * T) / a r = eps / 3 by field_simp] at h
    have hbEq : B ω lam sig ((t, y), (-(a r * T), a r * T * w)) = b u := by
      rw [← hs0, ← hx0]
    rw [hbEq, hpoint] at h
    have he : b u / a r + (lam * v (Fin.last k) + T * (lam ^ 2 / 2 - 1 / 24)) =
        (b u - (lam * (-(a r) * v (Fin.last k)) -
          a r * T * (lam ^ 2 / 2 - 1 / 24))) / a r := by
      field_simp
      ring
    rw [he, abs_div, abs_of_pos ha]
    exact h
  -- Use the telescoped time gaps to cancel their Green and normalizing contributions.
  have hΔsum : (∑ i, Δ i) = T := by
    simp only [Δ, deviationMesh_sum_differences, τ.2.1, sub_zero, T]
  have hlog : Real.log (d u) = (k : ℝ) * Real.log (a r) +
      ((∑ i, Real.log (g u i)) + b u) := by
    unfold d
    rw [Real.log_mul (pow_ne_zero _ ha.ne') (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ => (hg u i).ne') (Real.exp_ne_zero _)),
      Real.log_pow, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun i _ => (hg u i).ne')
        (Real.exp_ne_zero _), Real.log_prod (fun i _ => (hg u i).ne'), Real.log_exp]
  have hcost : Real.log (d u) / a r + polymerDeviationRate k τ lam u =
      (k : ℝ) * (Real.log (a r) / a r) +
        (((∑ i, Real.log (g u i) / a r) + ∑ i, (q i + Δ i / 24)) +
          (b u / a r + (lam * v (Fin.last k) + T * (lam ^ 2 / 2 - 1 / 24)))) := by
    rw [hlog, polymerDeviationRate_eq_sum_cost, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div, hΔsum]
    change _ + ((∑ i, q i) + lam * v (Fin.last k) + lam ^ 2 / 2 * T) = _
    ring
  have hj : |(k : ℝ) * (Real.log (a r) / a r)| ≤ eps / 3 := by
    exact le_of_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hrJac)
  rw [hcost]
  exact (abs_add_le _ _).trans ((add_le_add hj
    ((abs_add_le _ _).trans (add_le_add hgreenSum hbScale))).trans (by linarith))

private theorem continuous_polymerDeviationRate (k : ℕ) (τ : PolymerDeviationMesh k) (lam : ℝ) :
    Continuous (polymerDeviationRate k τ lam) := by
  have hv (i : Fin (k + 1)) :
      Continuous fun u : Fin k → ℝ => Fin.cons (α := fun _ => ℝ) 0 u i := by
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact continuous_apply i
  unfold polymerDeviationRate
  fun_prop

private theorem deviationLogProbability_mul_cancel {t : ℝ} {k : ℕ} {τ : PolymerDeviationMesh k}
    (r : PolymerDeviationScale t k τ) (m : ℝ) :
    ((|r.1|⁻¹ : ℝ) : EReal) * ↑(|r.1| * m) = ↑m := by
  have hr : |r.1| ≠ 0 := abs_ne_zero.mpr (ne_of_lt r.2.1)
  rw [← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

private theorem deviationLaw_weak_bounds {t : ℝ} {k : ℕ}
    (τ : PolymerDeviationMesh k) (lam : ℝ) (Q : BackwardPolymerLaw t)
    (hbox : ∀ C eps : ℝ, 0 < C → 0 < eps →
      ∀ᶠ r in polymerDeviationScaleFilter t k τ,
        ∃ d : (Fin k → ℝ) → ℝ, (∀ u, 0 < d u) ∧
          (polymerDeviationLaw t k τ r Q).toMeasure = volume.withDensity (fun u => ENNReal.ofReal (d u)) ∧
          ∀ u : Fin k → ℝ, (∀ i, |u i| ≤ C) →
            |Real.log (d u) / |r.1| + polymerDeviationRate k τ lam u| ≤ eps) :
    (∀ A : Set (Fin k → ℝ), IsOpen A →
      -(⨅ u ∈ A, (polymerDeviationRate k τ lam u : EReal)) ≤
        Filter.liminf (fun r => polymerDeviationLogProbability t k τ r Q A)
          (polymerDeviationScaleFilter t k τ)) ∧
    (∀ A : Set (Fin k → ℝ), IsCompact A →
      Filter.limsup (fun r => polymerDeviationLogProbability t k τ r Q A)
        (polymerDeviationScaleFilter t k τ) ≤ -(⨅ u ∈ A, (polymerDeviationRate k τ lam u : EReal))) := by
  let I := polymerDeviationRate k τ lam
  have hI := continuous_polymerDeviationRate k τ lam
  have hscale : Tendsto (fun r : PolymerDeviationScale t k τ => r.1)
      (polymerDeviationScaleFilter t k τ) atBot := tendsto_comap
  have haTop : Tendsto (fun r : PolymerDeviationScale t k τ => |r.1|)
      (polymerDeviationScaleFilter t k τ) atTop := tendsto_abs_atBot_atTop.comp hscale
  constructor
  · intro A hA
    -- Any interior point has a positive-volume ball with nearly its rate.
    apply EReal.neg_le.mpr
    refine le_iInf fun u => le_iInf fun hu => ?_
    apply EReal.neg_le.mpr
    rw [← EReal.coe_neg]
    by_contra! hbad
    obtain ⟨m, hmlo, hmhi⟩ := EReal.lt_iff_exists_real_btwn.mp hbad
    have hm : m < -I u := EReal.coe_lt_coe_iff.mp hmhi
    let eps := (-I u - m) / 3
    have heps : 0 < eps := by dsimp [eps]; linarith
    have hnear : A ∩ I ⁻¹' Set.Iio (I u + eps) ∈ 𝓝 u :=
      inter_mem (hA.mem_nhds hu) (hI.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (lt_add_of_pos_right _ heps)))
    obtain ⟨δ, hδ, hD⟩ := Metric.mem_nhds_iff.mp hnear
    let D := Metric.ball u δ
    have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
    have hDpos : 0 < volume D := Metric.measure_ball_pos volume u hδ
    have hDlt : volume D < ⊤ := measure_ball_lt_top
    let C := ‖u‖ + δ
    have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
    have hball (w : Fin k → ℝ) (hw : w ∈ D) (i : Fin k) : |w i| ≤ C := by
      have hdist : ‖w - u‖ < δ := by simpa only [D, Metric.mem_ball, dist_eq_norm] using hw
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm w i).trans ((norm_le_norm_sub_add w u).trans
        (by dsimp [C]; linarith))
    -- Absorb the fixed positive volume into one third of the exponential budget.
    have hlvol : 0 < (volume D).toReal := ENNReal.toReal_pos hDpos.ne' hDlt.ne
    have hsmall := (Real.tendsto_exp_atBot.comp
      (haTop.const_mul_atTop_of_neg (neg_lt_zero.mpr heps))).eventually
        (gt_mem_nhds hlvol)
    have hev : ∀ᶠ r in polymerDeviationScaleFilter t k τ,
        (m : EReal) ≤ polymerDeviationLogProbability t k τ r Q A := by
      filter_upwards [hbox C eps hC heps, hsmall] with r ⟨d, hd, hlaw, hcost⟩ hr
      have ha : 0 < |r.1| := abs_pos.mpr (ne_of_lt r.2.1)
      have hdens (w : Fin k → ℝ) (hw : w ∈ D) :
          Real.exp (|r.1| * (m + eps)) ≤ d w := by
        have h := neg_le_of_abs_le (hcost w (hball w hw))
        have hrate : I w < I u + eps := (hD hw).2
        have hlog : m + eps ≤ Real.log (d w) / |r.1| := by dsimp [eps] at *; linarith
        rw [← Real.exp_log (hd w)]
        exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (le_div_iff₀ ha).mp hlog)
      have hintegral : ENNReal.ofReal (Real.exp (|r.1| * (m + eps))) * volume D ≤
          (polymerDeviationLaw t k τ r Q).toMeasure D := by
        rw [hlaw, withDensity_apply _ hDm, ← Measure.restrict_apply_univ D, ← lintegral_const]
        exact lintegral_mono_ae ((ae_restrict_mem hDm).mono fun w hw => ENNReal.ofReal_le_ofReal
          (hdens w hw))
      have hvol : ENNReal.ofReal (Real.exp (-(eps * |r.1|))) ≤ volume D := by
        rw [← ENNReal.ofReal_toReal hDlt.ne]
        exact ENNReal.ofReal_le_ofReal (by simpa only [Function.comp_apply, neg_mul] using hr.le)
      have hmass : ENNReal.ofReal (Real.exp (|r.1| * m)) ≤
          (polymerDeviationLaw t k τ r Q).toMeasure A := by
        calc
          _ = ENNReal.ofReal (Real.exp (|r.1| * (m + eps))) *
              ENNReal.ofReal (Real.exp (-(eps * |r.1|))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            ring
          _ ≤ _ := (mul_le_mul' le_rfl hvol).trans (hintegral.trans
            (measure_mono fun w hw => (hD hw).1))
      have h := ENNReal.log_monotone hmass
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at h
      have hscaled := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr ha.le))
      rwa [deviationLogProbability_mul_cancel r m] at hscaled
    exact hmlo.not_ge (le_liminf_of_le (h := hev))
  · intro A hA
    by_cases hne : A.Nonempty
    · obtain ⟨u, hu, hmin⟩ := hA.exists_isMinOn hne hI.continuousOn
      have hInf : (⨅ w ∈ A, (I w : EReal)) = I u := le_antisymm
        (iInf₂_le u hu) (le_iInf fun w => le_iInf fun hw => EReal.coe_le_coe (hmin hw))
      change _ ≤ -(⨅ w ∈ A, (I w : EReal))
      rw [hInf, ← EReal.coe_neg]
      by_contra! hbad
      obtain ⟨m, hmlo, hmhi⟩ := EReal.lt_iff_exists_real_btwn.mp hbad
      let eps := (m + I u) / 2
      have heps : 0 < eps := by have := EReal.coe_lt_coe_iff.mp hmlo; dsimp [eps]; linarith
      obtain ⟨C₀, hC₀⟩ := hA.isBounded.exists_norm_le
      let C := max 1 C₀
      have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
      have hAfinite : volume A ≠ ⊤ := hA.measure_lt_top.ne
      -- Bound the whole compact set by its least cost times its finite volume.
      have hbig := (Real.tendsto_exp_atTop.comp (haTop.const_mul_atTop heps)).eventually
        (eventually_ge_atTop (volume A).toReal)
      have hev : ∀ᶠ r in polymerDeviationScaleFilter t k τ,
          polymerDeviationLogProbability t k τ r Q A ≤ (m : EReal) := by
        filter_upwards [hbox C eps hC heps, hbig] with r ⟨d, hd, hμ, hcost⟩ hr
        have ha : 0 < |r.1| := abs_pos.mpr (ne_of_lt r.2.1)
        have hdens (w : Fin k → ℝ) (hw : w ∈ A) :
            d w ≤ Real.exp (|r.1| * (m - eps)) := by
          have h := le_of_abs_le (hcost w fun i => (norm_le_pi_norm w i).trans
            ((hC₀ w hw).trans (le_max_right _ _)))
          have hlog : Real.log (d w) / |r.1| ≤ m - eps := by
            dsimp [eps] at *
            linarith [show I u ≤ I w from hmin hw]
          rw [← Real.exp_log (hd w)]
          exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (div_le_iff₀ ha).mp hlog)
        have hintegral : (polymerDeviationLaw t k τ r Q).toMeasure A ≤
            ENNReal.ofReal (Real.exp (|r.1| * (m - eps))) * volume A := by
          rw [hμ, withDensity_apply _ hA.isClosed.measurableSet,
            ← Measure.restrict_apply_univ A, ← lintegral_const]
          exact lintegral_mono_ae ((ae_restrict_mem hA.isClosed.measurableSet).mono
            fun w hw => ENNReal.ofReal_le_ofReal (hdens w hw))
        have hvol : volume A ≤ ENNReal.ofReal (Real.exp (eps * |r.1|)) := by
          rw [← ENNReal.ofReal_toReal hAfinite]
          exact ENNReal.ofReal_le_ofReal hr
        have hmass := hintegral.trans (mul_le_mul' le_rfl hvol)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          show |r.1| * (m - eps) + eps * |r.1| = |r.1| * m by ring] at hmass
        have h := ENNReal.log_monotone hmass
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at h
        have hscaled := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr ha.le))
        rwa [deviationLogProbability_mul_cancel r m] at hscaled
      exact hmhi.not_ge (limsup_le_of_le (h := hev))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp only [Set.mem_empty_iff_false, iInf_false, iInf_const, EReal.neg_top]
      apply limsup_le_of_le (hf := by isBoundedDefault)
      exact Eventually.of_forall fun (r : PolymerDeviationScale t k τ) => by
        simp only [polymerDeviationLogProbability, measure_empty, ENNReal.log_zero,
          EReal.coe_mul_bot_of_pos (inv_pos.mpr (abs_pos.mpr (ne_of_lt r.2.1))), le_refl]

/-- The finite-dimensional backward-polymer large deviation bounds of Q-LDP
hold on one environment event. The mesh density gives the open and compact
bounds, and the two exterior velocity estimates give the closed bound. -/
theorem backward_polymer_finite_dimensional_ldp_provider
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
      ∀ (t y lam : ℝ) (sig : BusemannSign) (k : ℕ) (τ : PolymerDeviationMesh k)
        (Q : BackwardPolymerLaw t),
        is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          polymer_finite_dimensional_ldp t k τ lam Q := by
  have hbox := polymerDeviationLaw_compact_log_density_ae ι P W hW hrecall Z hZ B hB
  have htight := polymerDeviationLaw_exponential_tightness_ae ι P W hW hrecall Z hZ B hB
  let : IsProbabilityMeasure P.1 := P.2.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  -- Use one completed measurable event for the density and exterior estimates.
  obtain ⟨N, hN, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp (hbox.and htight))
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).2 hNzero, ?_⟩
  intro ω hω t y lam sig k τ Q hQ
  obtain ⟨hw, ht⟩ := not_not.mp (fun hn => hω (hN hn))
  -- First establish the weak bounds from the compact log-density estimate.
  have hweak := deviationLaw_weak_bounds τ lam Q (by
    cases k with
    | succ k => exact hw t y lam sig (k + 1) (Nat.succ_pos k) τ Q hQ
    | zero =>
      -- The empty observation has density one on the singleton velocity space.
      intro C eps _ heps
      apply Eventually.of_forall
      intro r
      refine ⟨fun _ => 1, fun _ => one_pos, ?_, ?_⟩
      · change (polymerDeviationLaw t 0 τ r Q).toMeasure = volume.withDensity
          (fun _ => ENNReal.ofReal (1 : ℝ))
        simp only [ENNReal.ofReal_one]
        change _ = volume.withDensity 1
        rw [withDensity_one, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
        ext A _
        rcases A.eq_empty_or_nonempty with rfl | hA
        · simp only [measure_empty]
        · rw [Subsingleton.eq_univ_of_nonempty hA, measure_univ, measure_univ]
      · intro u _
        simpa only [polymerDeviationRate, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
          Real.log_one, zero_div, add_zero, abs_zero] using heps.le)
  -- Upgrade the compact upper bound with the mesh tail for the same law.
  exact ⟨hweak.1, polymerDeviationLaw_closed_upper τ lam Q hweak.2 (ht t y lam sig k τ Q hQ)⟩

end KPZErgodicity

end
