module

public import PathLaws.Polymer.OCY.FiniteStartSpectralDomain
public import PathLaws.Polymer.OCY.SpectralEntranceDensity
public import PathLaws.Whittaker.ForwardRange

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open KPZErgodicity.GridTail PathLaws.Polymer.OCY
open scoped BigOperators NNReal ENNReal Topology

noncomputable section

namespace KPZErgodicity.GridTail

open PathLaws.Whittaker
open scoped InnerProductSpace

private theorem whittaker_parseval_real (N : ℕ) (r u : TodaState N → ℝ)
    (hr : MemLp r 2 volume) (hu : MemLp u 2 volume)
    (hrJ : ∀ a, Integrable (fun y => (r y : ℂ) * giventalIntegral N y a))
    (huJ : ∀ a, Integrable (fun y => (u y : ℂ) * giventalIntegral N y a)) :
    let R := whittakerTransformReal N r hrJ
    let U := whittakerTransformReal N u huJ
    let q := fun a => R a * starRingEnd ℂ (U a) * sklyaninDensity N a
    Integrable (fun y => r y * u y) ∧ Integrable q ∧
      (∫ y, r y * u y) = (∫ a, q a).re := by
  intro R U q
  obtain ⟨T, ⟨hT, _⟩, _⟩ := existsUnique_whittaker_plancherel N
  let r₂ := hr.ofReal.toLp (fun y => (r y : ℂ))
  let u₂ := hu.ofReal.toLp (fun y => (u y : ℂ))
  let μ := sklyaninMeasure N
  let V := fun a => R a * starRingEnd ℂ (U a)
  -- Use the integral representatives of the isometry in the Sklyanin pairing.
  have hVeq : (fun a => inner ℂ (T u₂ a) (T r₂ a)) =ᵐ[μ] V := by
    filter_upwards [hT _ hu.ofReal huJ, hT _ hr.ofReal hrJ] with a ha hb
    change T u₂ a = U a at ha
    change T r₂ a = R a at hb
    rw [ha, hb]
    exact RCLike.inner_apply _ _
  have hV : Integrable V μ := (L2.integrable_inner (T u₂) (T r₂)).congr hVeq
  have hspec : inner ℂ (T u₂) (T r₂) = ∫ a, V a ∂μ :=
    (L2.inner_def _ _).trans (integral_congr_ae hVeq)
  -- On the spatial side both inputs are real.
  have hspace : inner ℂ u₂ r₂ = (∫ y, r y * u y : ℝ) := by
    rw [L2.inner_def]
    change (∫ y, inner ℂ (u₂ y) (r₂ y)) = Complex.ofReal (∫ y, r y * u y)
    rw [← integral_complex_ofReal (μ := volume) (f := fun y => r y * u y)]
    apply integral_congr_ae
    have huC : MemLp (fun y => (u y : ℂ)) 2 volume := hu.ofReal
    have hrC : MemLp (fun y => (r y : ℂ)) 2 volume := hr.ofReal
    filter_upwards [huC.coeFn_toLp, hrC.coeFn_toLp] with y hy hz
    change u₂ y = (u y : ℂ) at hy
    change r₂ y = (r y : ℂ) at hz
    rw [hy, hz, RCLike.inner_apply]
    simp only [Complex.conj_ofReal, Complex.ofReal_mul]
  -- Replace the measure with its real nonnegative density against volume.
  let d := fun a => ENNReal.ofReal (sklyaninDensity N a).re
  have hd : AEMeasurable d volume :=
    (Complex.continuous_re.comp (continuous_sklyaninDensity N)).measurable.aemeasurable.ennreal_ofReal
  have hdlt : ∀ᵐ a ∂(volume : Measure (TodaState N)), d a < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hq (a : TodaState N) : (d a).toReal • V a = q a := by
    obtain ⟨hreal, hnonneg⟩ := sklyaninDensity_real_nonneg N a
    change (ENNReal.ofReal (sklyaninDensity N a).re).toReal • V a =
      V a * sklyaninDensity N a
    rw [ENNReal.toReal_ofReal hnonneg, Complex.real_smul, mul_comm, ← hreal]
  change Integrable V (volume.withDensity d) at hV
  change inner ℂ (T u₂) (T r₂) = ∫ a, V a ∂volume.withDensity d at hspec
  rw [integrable_withDensity_iff_integrable_smul₀' hd hdlt] at hV
  rw [T.inner_map_map, hspace, integral_withDensity_eq_integral_toReal_smul₀ hd hdlt,
    integral_congr_ae (ae_of_all _ hq)] at hspec
  exact ⟨hr.integrable_mul hu, hV.congr (ae_of_all _ hq),
    (Complex.ofReal_re _).symm.trans (congrArg Complex.re hspec)⟩

end KPZErgodicity.GridTail

namespace KPZErgodicity.GridTail

noncomputable section

private theorem integral_finiteStart_endpoint_eq_spectral_test (N : ℕ) (τ : PositiveTime)
    (x : TodaState N) (g : CompactlySupportedContinuousMap (TodaState N) ℝ) :
    let W := PathLaws.DL.standardWienerPathLaw
    let t := τ.1.toNNReal
    let μ := ((entranceLaw N x 1).prod (brownianInputLaw N W)).map
      (fun w : TriangleCoordinates N × InputPaths N =>
        fun i => finiteStartTrianglePath N t x w.1 w.2 ⟨t, le_rfl⟩ i)
    let ψ := fun y => Classical.choose (existsUnique_whittaker_value N y).exists
    let J := fun (y a : TodaState N) =>
      have _h := integrable_whittaker_fourier N y a
      ∫ z, whittakerFourierIntegrand N y a z
    let K := fun y a => (J x (-a) / (ψ x : ℂ)) * whittakerEntranceIntegrand N τ y a
    let G := fun y => g y * (ψ y * (∫ a, K y a).re)
    Integrable g μ ∧ (∀ y, Integrable (K y)) ∧ Integrable G ∧
      (∫ y, g y ∂μ) = ∫ y, G y := by
  intro W t μ ψ J K G
  let u := fun y => g y * ψ y
  let A := fun a : TodaState N =>
    (J x a / (ψ x : ℂ)) * (Real.exp (-(τ : ℝ) * (∑ j, (a j)^2) / 2) : ℂ)
  obtain ⟨r, _, hr₂, hr₀, hriψ, hμ, hrJ⟩ := exists_finiteStart_whittaker_transform N τ W
    PathLaws.DL.standardWienerPathLaw_isBrownian x
  change μ = volume.withDensity (fun y => ENNReal.ofReal (r y * ψ y)) at hμ
  obtain ⟨hu₂, hKi, huJ, hGi, _, hG⟩ :=
    finiteStart_spectral_test_pairing N τ x g g.continuous g.hasCompactSupport
  change (∫ y, u y * (∫ a, K y a).re) =
    (∫ a, A a * starRingEnd ℂ (∫ y, (u y : ℂ) * J y a) * sklyaninDensity N a).re at hG
  -- Parseval identifies the actual endpoint test with the checked spectral pairing.
  obtain ⟨hru, _, hpair⟩ := whittaker_parseval_real N r u hr₂ hu₂ (fun a => (hrJ a).1) huJ
  have hspec : (∫ y, G y) = ∫ y, r y * u y := by
    calc
      _ = (∫ a, A a * starRingEnd ℂ (∫ y, (u y : ℂ) * J y a) * sklyaninDensity N a).re := by
        simpa only [G, u, mul_assoc] using hG
      _ = _ := by
        rw [hpair]
        apply congrArg Complex.re
        apply integral_congr_ae
        exact ae_of_all _ fun a => by
          change A a * _ * _ = (∫ y, (r y : ℂ) * J y a) * _ * _
          rw [(hrJ a).2]
          rfl
  -- The positive terminal Whittaker factor belongs to the probability density.
  let d := fun y => ENNReal.ofReal (r y * ψ y)
  have hd : AEMeasurable d volume := hriψ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hdlt : ∀ᵐ y ∂(volume : Measure (TodaState N)), d y < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hprod (y : TodaState N) : (d y).toReal • g y = r y * u y := by
    have hψ : 0 < ψ y := (Classical.choose_spec (existsUnique_whittaker_value N y).exists).2.1
    rw [show d y = ENNReal.ofReal (r y * ψ y) from rfl,
      ENNReal.toReal_ofReal (mul_nonneg (hr₀ y) hψ.le), smul_eq_mul]
    change (r y * ψ y) * g y = r y * (g y * ψ y)
    rw [mul_assoc, mul_comm (ψ y)]
  refine ⟨?_, hKi, ?_, ?_⟩
  · rw [hμ, integrable_withDensity_iff_integrable_smul₀' hd hdlt]
    exact hru.congr (ae_of_all _ fun y => (hprod y).symm)
  · exact hGi.congr (ae_of_all _ fun y => mul_assoc _ _ _)
  · rw [hμ, integral_withDensity_eq_integral_toReal_smul₀ hd hdlt, hspec]
    exact integral_congr_ae (ae_of_all _ hprod)

/-- The zero-drift endpoint law in O'Connell `gmy`(4) and BCF `OConthm`.
The terminal triangle and successive row-trace differences give the conditional
transform in `gmy`(3). The finite-start pairing applies the forward isometry of
`u` via `existsUnique_whittaker_plancherel`. That pairing and the compact-test
entrance limit fill in the details omitted in `gmy`(4). Brownian sign symmetry
transports the marginal. The full-vector reflection in BCF `remsym` gives the
polymer readout in the proof of `OConYorFluctThm`. -/
theorem ocy_zero_drift_spectral_law (N : ℕ) (τ : PositiveTime) (T : OCYTransform N) :
    ∃ h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x),
      let ρ := whittakerEntranceDensity N τ h
      let μ := (volume : Measure (TodaState N)).withDensity (fun x => ENNReal.ofReal (ρ x))
      let readout := fun B : InputPaths N =>
        fun j => T.1 (fun i => -B i) j τ
      let P := brownianInputLaw N PathLaws.DL.standardWienerPathLaw
      Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ IsProbabilityMeasure μ ∧
      AEMeasurable readout P ∧ P.map readout = μ ∧
      (∀ᵐ B ∂P, ocyPartition N τ B = Real.exp (-readout B (Fin.last N))) := by
  let h := integrable_whittaker_entrance N τ
  let ρ := whittakerEntranceDensity N τ h
  let W := PathLaws.DL.standardWienerPathLaw
  let P := brownianInputLaw N W
  let f := fun B : InputPaths N => fun j => T.1 B j τ
  let ν := P.map f
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (P.map f))
  -- The two compact-test limits now have identical finite-start terms.
  have hTest (g : CompactlySupportedContinuousMap (TodaState N) ℝ) :
      (∫ y, g y ∂ν) = ∫ y, g y * ρ y := by
    obtain ⟨_, _, hEndpoint⟩ := finiteStart_endpoint_test_tendsto N τ W
      PathLaws.DL.standardWienerPathLaw_isBrownian T g.toBoundedContinuousFunction
    obtain ⟨_, _, _, _, hSpectral⟩ :=
      finiteStart_spectral_integrals_tendsto N τ g g.continuous g.hasCompactSupport
    apply tendsto_nhds_unique hEndpoint
    exact hSpectral.congr (fun n =>
      (integral_finiteStart_endpoint_eq_spectral_test N τ
        (entranceRow N (n : ℝ)) g).2.2.2.symm)
  -- Compact tests recover nonnegativity and the density of the probability law.
  obtain ⟨hρ₀, hρi, hν⟩ := continuous_density_of_compact_tests ν volume ρ
    (continuous_whittakerEntranceDensity N τ h) hTest
  have hprob : IsProbabilityMeasure (volume.withDensity (fun y => ENNReal.ofReal (ρ y))) :=
    hν ▸ inferInstanceAs (IsProbabilityMeasure ν)
  -- Apply Brownian sign symmetry and then the reflected polymer identity.
  exact ⟨h, hρi, hρ₀, hprob, (measurable_ocy_negated_readout N τ T).aemeasurable,
    (ocy_negated_readout_map_eq N τ T).trans hν, ocyPartition_eq_exp_neg_last_ae N τ T⟩



end
end KPZErgodicity.GridTail
end
