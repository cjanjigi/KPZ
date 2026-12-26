module

public import KPZErgodicity.Main.Synchronization.SignedGrowthInitialData
public import KPZErgodicity.Frozen.Main.Synchronization.AttractorFamily
public import KPZErgodicity.Frozen.Main.Synchronization.SamplewiseAttractorBasin
import KPZErgodicity.Main.Synchronization.ShiftedBusemannCoordinates
import KPZErgodicity.AppendixC.Provider.InitialData.StationaryDatumMemInitialDataClassIff
import KPZInvariance.SettingAux
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixC AppendixCExtension
open scoped ENNReal NNReal Topology

noncomputable section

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
private theorem exists_shiftInvariant_conull_subset {Ω : Type*} [MeasurableSpace Ω]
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
private def exponentialSlopeProfile (lam : ℝ) : Profile := by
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

/-- The state family lies in the samplewise basin of `def:HHla` on one event
for each countable unbounded time set, as in `thm:1f1s.finH`.
The datum from `signed_growth_initial_data` and the identities from
`shifted_busemann_coordinates` give the sampled restriction on an invariant
conull set. The stationary exponential gives the restriction on its complement
via `stationary_datum_mem_initial_data_class_iff_provider`. -/
theorem sampled_basin_membership
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : SHEModel HermiteSobolev.HDual)
      (_hP : M.probability = HermiteSobolev.completedMeasure P.1)
      (_hrecall : ∀ (h : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 h) ω = HermiteSobolev.evaluation h ω)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B)
      (A : HermiteSobolev.HDual → AttractorFamily)
      (_hA : ∀ᵐ ω ∂M.probability, ∀ lam sig, is_attractor_state (B ω) lam sig (A ω lam sig)),
    ∀ (T : Set ℝ≥0), T.Countable → ¬ BddAbove T →
      ∀ᵐ ω ∂M.probability, ∀ lam sig,
        A ω lam sig ∈ samplewiseAttractorBasin (fun r ω => M.noiseShift r ω) lam T ω := by
  intro M hP hrecall B hB A hA T hT _
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  -- Use the S2 growth event and make S3 simultaneous over the generated subgroup.
  let G := AddSubgroup.closure ((fun t : ℝ≥0 => (t : ℝ)) '' T)
  let : Countable G := countable_addSubgroup_closure (hT.image _)
  have hshift : ∀ᵐ ω ∂M.probability, ∀ r : G, ∀ lam sig x,
      B (M.noiseShift (r : ℝ) ω) lam sig ((0, 0), (0, x)) =
        B ω lam sig (((r : ℝ), 0), ((r : ℝ), x)) :=
    ae_all_iff.mpr fun r => shifted_busemann_coordinates ι P M hP hrecall B hB r
  have hgood := (signed_growth_initial_data ι P M hP hrecall B hB).and (hA.and hshift)
  -- Retain the S2–S4 properties on the invariant conull subset of their common event.
  obtain ⟨E, hE, hgood_on, hinvariant⟩ := exists_shiftInvariant_conull_subset M G hgood
  classical
  filter_upwards [hE] with ω hω
  intro lam sig
  -- Patch the profile family before checking the sampled orbit at every sample.
  let f (v : HermiteSobolev.HDual) : Profile :=
    if v ∈ E then (A v lam sig).1 else exponentialSlopeProfile lam
  have hf_on (v : HermiteSobolev.HDual) (hv : v ∈ E) : f v = (A v lam sig).1 := ite_eq_left hv
  have hf_off (v : HermiteSobolev.HDual) (hv : v ∉ E) :
      f v = exponentialSlopeProfile lam := ite_eq_right hv
  have hsampled (v : HermiteSobolev.HDual) :
      sampledOrbitDatum (fun r w => M.noiseShift r w) T f v ∈ sampledInitialDataClass lam T := by
    have htime (t : T) : -(t.1 : ℝ) ∈ G :=
      G.neg_mem (AddSubgroup.subset_closure ⟨t.1, t.2, rfl⟩)
    have hstay (t : T) : M.noiseShift (-(t.1 : ℝ)) v ∈ E ↔ v ∈ E :=
      hinvariant v ⟨_, htime t⟩
    by_cases hv : v ∈ E
    · -- S2 gives a full-time datum whose samples agree by S3 and the S4 state readout.
      obtain ⟨F, hF, hFvalue, _⟩ := (hgood_on v hv).1 lam sig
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

end

end KPZErgodicity

end
