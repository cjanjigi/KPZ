module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastGreenField
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsAttractorClass
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsNormalizedSignedProfile
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSampledProfileInvariant
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasBasinPullbackLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasStrictAttractorSeparation
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
import HermiteSobolev.Gaussian.CanonicalLaw
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms
import KPZErgodicity.Main.Synchronization.SignedGrowthInitialData
import KPZErgodicity.Main.Synchronization.SignSeparation
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance
import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleRegular
import KPZErgodicity.AppendixC.Provider.InitialData.StationaryDatumMemInitialDataClassIff
import KPZInvariance.SettingAux
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Data.Finsupp.Encodable

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixC AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

-- The basin argument of sampled_basin_membership uses a countable shift subgroup
-- and a stationary profile on the complement of its invariant event.
-- Finite integer combinations of a countable set form a countable subgroup.
private theorem countable_addSubgroup_closure {S : Set ℝ} (hS : S.Countable) :
    Countable (AddSubgroup.closure S) := by
  let : Countable S := hS.to_subtype
  apply Set.Countable.to_subtype
  refine (Set.countable_range (fun a : S →₀ ℤ => a.sum fun s n => n • (s : ℝ))).mono ?_
  intro r hr
  rw [← Subtype.range_coe (s := S)] at hr
  obtain ⟨a, ha⟩ := AddSubgroup.exists_finsupp_of_mem_closure_range
    (fun s : S => (s : ℝ)) r hr
  exact ⟨a, ha.symm⟩

-- Intersect the translates of the good event under the countable subgroup.
private theorem exists_shiftInvariant_conull_subset {Ω : Type u} [MeasurableSpace Ω]
    (M : SHEModel Ω) (G : AddSubgroup ℝ) [Countable G]
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂M.probability, p ω) :
    ∃ E : Set Ω, (∀ᵐ ω ∂M.probability, ω ∈ E) ∧ (∀ ω ∈ E, p ω) ∧
      ∀ (ω : Ω) (s : G), M.noiseShift (s : ℝ) ω ∈ E ↔ ω ∈ E := by
  let E : Set Ω := {ω | ∀ r : G, p (M.noiseShift (r : ℝ) ω)}
  -- Measure preservation keeps the countable intersection conull.
  have hE : ∀ᵐ ω ∂M.probability, ω ∈ E :=
    ae_all_iff.mpr fun r : G => (M.shiftPreserving (r : ℝ)).quasiMeasurePreserving.ae hp
  have hgood_on (ω : Ω) (hω : ω ∈ E) : p ω := by
    have h : p (M.noiseShift 0 ω) := hω (0 : G)
    rwa [M.shift_zero] at h
  -- Adding a subgroup element reindexes the intersection. Subtraction reverses it.
  have hinvariant (ω : Ω) (s : G) : M.noiseShift (s : ℝ) ω ∈ E ↔ ω ∈ E := by
    constructor
    · intro h
      change ∀ r : G, p (M.noiseShift (r : ℝ) ω)
      intro r
      have hr : p (M.noiseShift ((r : ℝ) - (s : ℝ)) (M.noiseShift (s : ℝ) ω)) :=
        h (r - s)
      rwa [← M.shift_add, sub_add_cancel] at hr
    · intro h
      change ∀ r : G, p (M.noiseShift (r : ℝ) (M.noiseShift (s : ℝ) ω))
      intro r
      have hr : p (M.noiseShift ((r : ℝ) + (s : ℝ)) ω) := h (r + s)
      rwa [M.shift_add] at hr
  exact ⟨E, hE, hgood_on, hinvariant⟩

-- The deterministic profile used off the invariant event belongs to CICM.
private noncomputable def exponentialSlopeProfile (lam : ℝ) : Profile := by
  let f : C(ℝ, ℝ) := ⟨fun x => lam * x, continuous_const.mul continuous_id⟩
  refine ⟨fun x => Real.exp (f x), Real.continuous_exp.comp f.continuous,
    fun x => Real.exp_pos (f x), ?_⟩
  -- The linear logarithm is dominated by an absolute linear envelope.
  have henv (x : ℝ) : f x ≤ 0 + |lam| * |x| := by
    change lam * x ≤ 0 + |lam| * |x|
    rw [zero_add, ← abs_mul]
    exact le_abs_self _
  intro a ha
  have hi := KPZInvariance.integrable_gaussian_exp_of_linear_envelope f 0 |lam| henv a ha
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => (mul_pos (Real.exp_pos _) (Real.exp_pos (f x))).le)]
  exact ENNReal.ofReal_lt_top

-- The stationary exponential supplies a full-time extension on the complement.
private theorem stationary_exponentialSlopeProfile_mem_initialDataClass (lam : ℝ) :
    stationaryDatum (positiveProfile (exponentialSlopeProfile lam)) ∈ initialDataClass lam := by
  let g := positiveProfile (exponentialSlopeProfile lam)
  have hg : Measurable g := (exponentialSlopeProfile lam).2.1.measurable.subtype_mk
  have hlog (x : ℝ) : Real.log (g x : ℝ) = lam * x := Real.log_exp _
  -- The logarithm is bounded on every compact set.
  have hlocal : locally_bounded_log g := by
    intro K hK
    have hcont : Continuous (fun x : ℝ => |lam * x|) :=
      (continuous_const.mul continuous_id).abs
    obtain ⟨M, hM⟩ := (hK.image hcont).bddAbove
    exact ⟨M, fun x hx => (hlog x).symm ▸ hM (Set.mem_image_of_mem _ hx)⟩
  -- On each ray the normalized logarithm is constant, with opposite signs.
  have hpos (x : PositiveReal) : Real.log (g x : ℝ) / (x : ℝ) = lam := by
    rw [hlog, mul_div_cancel_right₀ _ x.2.ne']
  have hneg (x : NegativeReal) : Real.log (g x : ℝ) / |(x : ℝ)| = -lam := by
    rw [hlog, abs_of_neg x.2, div_neg, mul_div_cancel_right₀ _ x.2.ne]
  apply (stationary_datum_mem_initial_data_class_iff_provider lam g hg hlocal).2
  refine ⟨?_, ?_, ?_⟩
  · intro hlam
    refine ⟨?_, ?_⟩
    · exact (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun x => (congrArg (fun z : ℝ => (z : EReal)) (hneg x)).le)).trans_lt
        (EReal.coe_lt_coe_iff.mpr (neg_lt_self hlam))
    · simp only [hpos]
      exact tendsto_const_nhds
  · intro hlam
    refine ⟨?_, ?_⟩
    · simp only [hneg, abs_of_neg hlam]
      exact tendsto_const_nhds
    · have hlt : lam < |lam| := hlam.trans (abs_pos.mpr hlam.ne)
      exact (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun x => (congrArg (fun z : ℝ => (z : EReal)) (hpos x)).le)).trans_lt
        (EReal.coe_lt_coe_iff.mpr hlt)
  · intro hlam
    apply limsup_le_of_le (by isBoundedDefault)
    exact Eventually.of_forall fun x => by simp [hlog, hlam]

-- Normalization at zero preserves the signed exponential representative.
private theorem is_attractor_state_of_attractorClass {b : SignedCocycle}
    {lam : ℝ} {sig : BusemannSign} {f : State}
    (hf : IsAttractorClass b lam sig f) (hzero : attractorProfile b lam sig 0 = 1) :
    is_attractor_state b lam sig f := by
  obtain ⟨g, hg, rfl⟩ := hf
  intro x
  change g.1 x / g.1 0 = _
  rw [hg x, hg 0, hzero, div_one]

-- The remote datum and the shifted coordinates agree at every negative
-- sample time, as in thm:1f1s.finH.
private theorem ambient_sampled_basin_membership {Ω : Type u} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle) (A : Ω → AttractorFamily)
    (hgrowth : ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign),
      ∃ F : InitialDatum, F ∈ initialDataClass lam ∧
        ∀ r x, (F r x : ℝ) = Real.exp (B ω lam sig (((r : ℝ), 0), ((r : ℝ), x))))
    (hshifted : ∀ r : ℝ, ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign) (x : ℝ),
      B (M.noiseShift r ω) lam sig ((0, 0), (0, x)) = B ω lam sig ((r, 0), (r, x)))
    (hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, is_attractor_state (B ω) lam sig (A ω lam sig))
    (T : Set ℝ≥0) (hT : T.Countable) :
    ∀ᵐ ω ∂M.probability, ∀ lam sig,
      A ω lam sig ∈ samplewiseAttractorBasin (fun r ω => M.noiseShift r ω) lam T ω := by
  -- Make the coordinate identities simultaneous over the generated subgroup.
  let G := AddSubgroup.closure ((fun t : ℝ≥0 => (t : ℝ)) '' T)
  let : Countable G := countable_addSubgroup_closure (hT.image _)
  have hshift : ∀ᵐ ω ∂M.probability, ∀ r : G, ∀ lam sig x,
      B (M.noiseShift (r : ℝ) ω) lam sig ((0, 0), (0, x)) =
        B ω lam sig (((r : ℝ), 0), ((r : ℝ), x)) :=
    ae_all_iff.mpr fun r => hshifted (r : ℝ)
  have hgood := hgrowth.and (hA.and hshift)
  -- Retain the growth and coordinate identities on the invariant conull subset of their common event.
  obtain ⟨E, hE, hgood_on, hinvariant⟩ := exists_shiftInvariant_conull_subset M G hgood
  classical
  filter_upwards [hE] with ω hω
  intro lam sig
  -- Patch the profile family before checking the sampled orbit at every sample.
  let f (v : Ω) : Profile :=
    if v ∈ E then (A v lam sig).1 else exponentialSlopeProfile lam
  have hf_on (v : Ω) (hv : v ∈ E) : f v = (A v lam sig).1 := ite_eq_left hv
  have hf_off (v : Ω) (hv : v ∉ E) :
      f v = exponentialSlopeProfile lam := ite_eq_right hv
  have hsampled (v : Ω) :
      sampledOrbitDatum (fun r w => M.noiseShift r w) T f v ∈ sampledInitialDataClass lam T := by
    have htime (t : T) : -(t.1 : ℝ) ∈ G :=
      G.neg_mem (AddSubgroup.subset_closure ⟨t.1, t.2, rfl⟩)
    have hstay (t : T) : M.noiseShift (-(t.1 : ℝ)) v ∈ E ↔ v ∈ E :=
      hinvariant v ⟨_, htime t⟩
    by_cases hv : v ∈ E
    · -- The full-time datum agrees with the sampled state by the coordinate identity.
      obtain ⟨F, hF, hFvalue⟩ := (hgood_on v hv).1 lam sig
      refine ⟨F, hF, ?_⟩
      funext t x
      let r : G := ⟨_, htime t⟩
      have hshifted := (hstay t).2 hv
      have hstate := (hgood_on _ hshifted).2.1 lam sig x
      have hcov := (hgood_on v hv).2.2 r lam sig x
      apply Subtype.ext
      calc
        _ = Real.exp (B v lam sig (((r : ℝ), 0), ((r : ℝ), x))) :=
          hFvalue ⟨-(t.1 : ℝ), neg_nonpos.mpr t.1.property⟩ x
        _ = (A (M.noiseShift (r : ℝ) v) lam sig).1.1 x :=
          (congrArg Real.exp hcov.symm).trans hstate.symm
        _ = _ := congrArg (fun p : Profile => p.1 x) (hf_on _ hshifted).symm
    · -- The whole sampled orbit stays in the complement, so use the stationary datum.
      refine ⟨stationaryDatum (positiveProfile (exponentialSlopeProfile lam)),
        stationary_exponentialSlopeProfile_mem_initialDataClass lam, ?_⟩
      funext t x
      apply Subtype.ext
      exact congrArg (fun p : Profile => p.1 x) (hf_off _ (fun ht => hv ((hstay t).1 ht))).symm
  -- Normalize the global representative and evaluate it on the conull set.
  refine ⟨fun v => normalize (f v), ⟨f, fun _ => rfl, hsampled⟩, ?_⟩
  change normalize (f ω) = A ω lam sig
  rw [hf_on ω hω]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (A ω lam sig).1.1 x / (A ω lam sig).1.1 0 = (A ω lam sig).1.1 x
  rw [(A ω lam sig).2, div_one]

-- Apply NEBus2 and cocycle additivity at the sampled times in thm:1f1s.phi-inv.
private theorem ambient_eternal_evolution_sampled_times {Ω : Type u} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) (A : Ω → AttractorFamily)
    (hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, is_attractor_state (B ω) lam sig (A ω lam sig))
    (hshifted : ∀ r : ℝ, ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign) (x : ℝ),
      B (M.noiseShift r ω) lam sig ((0, 0), (0, x)) = B ω lam sig ((r, 0), (r, x)))
    (hrecovery : ∀ᵐ ω ∂M.probability,
      busemann_cocycle_identity (B ω) ∧ busemann_green_recovery (M.green ω) (B ω))
    (T : Set ℝ≥0) (hT : T.Countable) :
    ∀ᵐ ω ∂M.probability, ∀ lam sig, IsSampledProfileInvariant M D T ω (fun ω' => A ω' lam sig) := by
  -- At each sampled shift, the physical formula and the representative hold
  -- by measure preservation. Intersect with both fixed-shift covariance events.
  have hphysical := (ae_ball_iff hT).mpr (fun (r : ℝ≥0) _ =>
    (M.shiftPreserving (r : ℝ)).quasiMeasurePreserving.ae hD.2.2.2.2)
  have hstate := (ae_ball_iff hT).mpr (fun (r : ℝ≥0) _ =>
    (M.shiftPreserving (r : ℝ)).quasiMeasurePreserving.ae hA)
  have hgreen := (ae_ball_iff hT).mpr (fun (r : ℝ≥0) _ =>
    green_shift_covariance_provider M (r : ℝ))
  have hcoord := (ae_ball_iff hT).mpr (fun (r : ℝ≥0) _ =>
    hshifted (r : ℝ))
  filter_upwards [hrecovery, hphysical, hstate, hgreen, hcoord]
    with ω hωrecovery hωphysical hωstate hωgreen hωcoord
  obtain ⟨hadd, hrecover⟩ := hωrecovery
  intro lam sig s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · -- The coincident-time case is the identity at zero duration.
    rw [tsub_self, (she_cocycle_regular_provider D).1]
  -- The shifted representative is the Busemann profile anchored at its sampled time.
  let b := B ω lam sig
  have hprofile (r : ℝ≥0) (hr : r ∈ T) (x : ℝ) :
      (A (M.noiseShift (r : ℝ) ω) lam sig).1.1 x =
        Real.exp (b (((r : ℝ), 0), ((r : ℝ), x))) :=
    (hωstate r hr lam sig x).trans (congrArg Real.exp (hωcoord r hr lam sig x))
  let f := A (M.noiseShift (s : ℝ) ω) lam sig
  have hf : f.1.1 = fun y => Real.exp (b (((s : ℝ), 0), ((s : ℝ), y))) :=
    funext (hprofile s hs)
  have hduration : 0 < t - s := tsub_pos_of_lt hlt
  have hstR : (s : ℝ) < (t : ℝ) := by exact_mod_cast hlt
  have haddtime : ((t - s : ℝ≥0) : ℝ) + (s : ℝ) = (t : ℝ) := by
    rw [NNReal.coe_sub hst, sub_add_cancel]
  obtain ⟨d, hd, hnum⟩ := hωphysical s hs (t - s) hduration f
  -- Green covariance transports both the numerator and the denominator.
  have hvalue (x v : ℝ)
      (hv : GreensCDRP.she_solution_value (M.green (M.noiseShift (s : ℝ) ω))
        1 0 (t - s : ℝ≥0) x hduration f.1.1 v) :
      v = Real.exp (b (((s : ℝ), 0), ((t : ℝ), x))) := by
    have hkernel (y : ℝ) :
        GreensCDRP.greenFunction (M.green (M.noiseShift (s : ℝ) ω))
          1 0 y (t - s : ℝ≥0) x hduration =
        GreensCDRP.greenFunction (M.green ω) 1 (s : ℝ) y (t : ℝ) x hstR := by
      simpa only [zero_add, haddtime] using hωgreen s hs 0 y (t - s : ℝ≥0) x hduration
    -- The physical real integral becomes the recovery integral after the
    -- Green shift and the identification of the initial profile.
    have hphysicalValue := hv.2.2.2.2.2.2
    have hintegral :
        (∫ y, GreensCDRP.greenFunction (M.green (M.noiseShift (s : ℝ) ω))
          1 0 y (t - s : ℝ≥0) x hduration * f.1.1 y) =
        ∫ y, signedRecoveryIntegrand (M.green ω) b s 0 s t x hstR y := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hkernel y, hf]
      rfl
    exact hphysicalValue.trans (hintegral.trans (hrecover s t s 0 x lam sig hstR).2.2.symm)
  have hden := hvalue 0 d hd
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨n, hn, hratio⟩ := hnum x
  -- Additivity at the terminal spatial origin cancels its positive exponential.
  have hcancel :
      b (((s : ℝ), 0), ((t : ℝ), 0)) + b (((t : ℝ), 0), ((t : ℝ), x)) =
        b (((s : ℝ), 0), ((t : ℝ), x)) :=
    hadd lam sig s 0 t 0 t x
  calc
    _ = n / d := hratio
    _ = Real.exp (b (((t : ℝ), 0), ((t : ℝ), x))) := by
      rw [hvalue x n hn, hden, ← hcancel, Real.exp_add,
        mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
    _ = _ := (hprofile t ht x).symm

set_option linter.unusedVariables false in
/-- The past-Green family in `thm:1f1s` satisfies the basin, sampled evolution,
and separation assertions at the supplied SHE cocycle. The conditional inputs
are `exists_past_attractor_family` (KM-PROVE-RT-SYNC-FAMILY-WIRE),
`shifted_profile_coordinates` (KM-PROVE-RT-SYNC-SHIFT-WIRE),
`basin_pullback_ae` (KM-PROVE-RT-SYNC-BASIN-WIRE), and
`canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE). -/
theorem simultaneous_attraction_of_cocycle_provider_of_deps
    (h_exists_past_attractor_family :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B),
      ∃ A : Ω → AttractorFamily,
            @Measurable _ _ (pastGreenField M.green) attractorFamilySigma A ∧
            (∀ lam sig, Measurable (fun ω => A ω lam sig)) ∧
            ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
    (h_shifted_profile_coordinates :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B) (r : ℝ),
      ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign) (x : ℝ),
            B (M.noiseShift r ω) lam sig ((0, 0), (0, x)) =
              B ω lam sig ((r, 0), (r, x)))
    (h_basin_pullback_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (M : SHEModel Ω) (B : Ω → SignedCocycle)
          (hB : ∃ D, Reconstructs D M.probability M.green B)
          (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
          (hD : is_she_cocycle M N D) (A : Ω → AttractorFamily)
          (hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig))
          (T : Set ℝ≥0) (hT : T.Countable) (hunbounded : ¬ BddAbove T),
      ∀ᵐ ω ∂M.probability, ∀ lam sig, lam ∉ exceptionalSlopes (B ω) →
            HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig))
    (h_canonical_pair_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D μ Z B)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
          (B₀ : HDual → SignedCocycle) (hB₀ : is_original_noise_busemann P.1 W₀ Z₀ B₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving _ _ _ (completedSigma P.1) π μ (completedMeasure P.1) ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π) ∧
            (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω))) {Ω : Type u} [MeasurableSpace Ω]
    (M : SHEModel Ω)
    (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
    (hD : is_she_cocycle M N D) :
    ∃ A : Ω → AttractorFamily,
      @Measurable _ _ (pastGreenField M.green) attractorFamilySigma A ∧
      ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
        ∃ E : Set Ω,
          MeasurableSet E ∧
          M.probability E = 1 ∧ ∀ ω ∈ E, ∀ (lam : ℝ) (sig : BusemannSign),
          IsAttractorClass (B ω) lam sig (A ω lam sig) ∧
          A ω lam sig ∈ samplewiseAttractorBasin
            (fun r ω => M.noiseShift r ω) lam T ω ∧
          IsNormalizedSignedProfile (B ω) lam sig ∧
          IsSampledProfileInvariant M D T ω (fun ω' => A ω' lam sig) ∧
          (lam ∉ exceptionalSlopes (B ω) →
            HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig)) ∧
          (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam) := by
  classical
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : M.probability.IsComplete := M.complete
  -- Choose the raw past-Green family before any sampling set.
  obtain ⟨A, hAm, _, hA⟩ := h_exists_past_attractor_family M B hB
  refine ⟨A, hAm, ?_⟩
  -- Construct the reference noise, Green field, and signed Busemann field.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨W₀, hwhite, hrecall⟩ := exists_white_noise_extension_provider ι P
  have hW₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W₀).mp hwhite
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  have hZ₀completed := GreensCDRP.isNormalizedGreenField_completion hZ₀
  obtain ⟨B₀, hB₀, _, _, _, E₀, hE₀m, hE₀one, hE₀⟩ :=
    exists_busemann_process_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  obtain ⟨π, hπ, _, hfields⟩ :=
    h_canonical_pair_ae M.probability M.noise M.whiteNoise M.green M.rnField B hB
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  -- Equip the reference fields with the canonical shifts for the growth and separation lemmas.
  obtain ⟨a, ha, _⟩ := exists_unique_l2_actions_provider
  let U : L2Actions := ⟨a, ha⟩
  obtain ⟨v, hv, _⟩ := exists_unique_test_actions_provider ι U
  let V : TestActions ι U := ⟨v, hv⟩
  obtain ⟨G, hG, _⟩ := exists_unique_dual_automorphisms_provider ι U V
  let : MeasurableSpace HDual := completedSigma P.1
  obtain ⟨hPc, _, _, M₀, _, _, hM₀P, hM₀W, _, _, _, _, _, _, _, _⟩ :=
    exists_canonical_ergodicity_models_provider ι U V P W₀ G hwhite hrecall hG
  let Mc : @SHEModel HDual (completedSigma P.1) := { M₀ with
    green := Z₀
    rnField := by
      rw [hM₀P, hM₀W]
      exact hZ₀completed }
  have hMcP : Mc.probability = completedMeasure P.1 := hM₀P
  have hMcW : Mc.noise = W₀ := hM₀W
  have hMcrecall (f : H) (ω : HDual) : Mc.noise (ι.1 f) ω = evaluation f ω := by
    rw [hMcW, hrecall]
  have hMcB : is_original_noise_busemann P.1 Mc.noise Mc.green B₀ := hMcW.symm ▸ hB₀
  have hπq := hπ.quasiMeasurePreserving
  -- Pull the simultaneous signed growth and normalized profile assertions back along π.
  have hgrowth := signed_growth_initial_data ι P Mc hMcP hMcrecall B₀ hMcB
  rw [hMcP] at hgrowth
  have hprofiles : ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign),
      (∃ F : InitialDatum, F ∈ initialDataClass lam ∧
        ∀ r x, (F r x : ℝ) = Real.exp (B ω lam sig (((r : ℝ), 0), ((r : ℝ), x)))) ∧
      IsNormalizedSignedProfile (B ω) lam sig := by
    filter_upwards [hπq.ae hgrowth, hfields] with ω hg hω
    rw [hω.2]
    intro lam sig
    obtain ⟨F, hF, hFvalue, hpos, hcont, hzero, _⟩ := hg lam sig
    exact ⟨⟨F, hF, hFvalue⟩, hpos, hcont, hzero⟩
  -- Use the same map to transfer the strict inequalities at exceptional slopes.
  have hsep := attractor_sign_separation ι P Mc hMcP hMcrecall B₀ hMcB
  rw [hMcP] at hsep
  have hseparation : ∀ᵐ ω ∂M.probability, ∀ lam, lam ∈ exceptionalSlopes (B ω) →
      HasStrictAttractorSeparation (B ω) lam := by
    filter_upwards [hπq.ae hsep, hfields] with ω hs hω
    rw [hω.2]
    exact hs
  -- Transfer additivity and recovery together with both field identities.
  have hE₀ae : ∀ᵐ ω ∂completedMeasure P.1, ω ∈ E₀ := by
    let : IsProbabilityMeasure (completedMeasure P.1) := hPc
    exact (mem_ae_iff_prob_eq_one hE₀m).mpr hE₀one
  have hrecovery : ∀ᵐ ω ∂M.probability,
      busemann_cocycle_identity (B ω) ∧ busemann_green_recovery (M.green ω) (B ω) := by
    filter_upwards [hπq.ae hE₀ae, hfields] with ω hωE hω
    rw [hω.1, hω.2]
    have h := hE₀ (π ω) hωE
    exact ⟨h.2.2.1, h.2.2.2.2⟩
  -- Read the chosen family's normalized representatives on the common event.
  have hstate : ∀ᵐ ω ∂M.probability, ∀ lam sig, is_attractor_state (B ω) lam sig (A ω lam sig) := by
    filter_upwards [hA, hprofiles] with ω ha hp
    intro lam sig
    exact is_attractor_state_of_attractorClass (ha lam sig) (hp lam sig).2.2.2
  intro T hT hunbounded
  -- Use the ambient shifts for the basin and the supplied cocycle for evolution.
  have hshift := h_shifted_profile_coordinates M B hB
  have hbasin := ambient_sampled_basin_membership M B A
    (hprofiles.mono fun _ hp lam sig => (hp lam sig).1) hshift hstate T hT
  have hevolution := ambient_eternal_evolution_sampled_times M B N D hD A hstate hshift hrecovery T hT
  have hpullback := h_basin_pullback_ae M B hB N D hD A hA T hT hunbounded
  -- Intersect the events before quantifying over slopes and signs.
  have hcommon : ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign),
      IsAttractorClass (B ω) lam sig (A ω lam sig) ∧
      A ω lam sig ∈ samplewiseAttractorBasin (fun r ω => M.noiseShift r ω) lam T ω ∧
      IsNormalizedSignedProfile (B ω) lam sig ∧
      IsSampledProfileInvariant M D T ω (fun ω' => A ω' lam sig) ∧
      (lam ∉ exceptionalSlopes (B ω) →
        HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig)) ∧
      (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam) := by
    filter_upwards [hA, hbasin, hprofiles, hevolution, hpullback, hseparation]
      with ω ha hb hp he hl hs
    intro lam sig
    exact ⟨ha lam sig, hb lam sig, (hp lam sig).2, he lam sig, hl lam sig, hs lam⟩
  -- Take the complement of a measurable null superset of the exceptional event.
  obtain ⟨bad, hbad, hbadm, hbadzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hcommon)
  exact ⟨badᶜ, hbadm.compl, (prob_compl_eq_one_iff hbadm).mpr hbadzero,
    fun ω hω => not_not.mp fun hn => hω (hbad hn)⟩

end KPZErgodicity.RealizationTransfer.Proofs

end
