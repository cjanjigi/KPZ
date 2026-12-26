module

public import KPZErgodicity.Main.Shape.CghFiniteOcyInputLaw
public import GreensCDRP.Integrable.OcyNarrowWedgeScalingAux
public import GreensCDRP.Integrable.OcyNarrowWedgeScalingDefs
public import PathLaws.Polymer.OCY.TodaSpectralEntranceDefs
public import GreensCDRP.Chaos.Positivity.Positive
public import GreensCDRP.Chaos.Provider.RnFieldAeEq
public import GreensCDRP.GaussianAdapters.HeatKernel
public import KPZHorizon.Provider.OCY.ScalingLimit.ExistsOcyScalingCoupling
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Data.PNat.Interval

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY PathLaws.Polymer.SemiDiscrete

/-- The forward unit-temperature rows have the Brownian input law. This is a
Lean adapter of `KPZErgodicity.cgh_finite_ocy_input_law`, using row relabeling
to convert its reversed-row law to the forward order. -/
theorem forward_ocy_input_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℤ → Ω → C(ℝ, ℝ))
    (hBmeas : ∀ j, Measurable (B j))
    (hB : ∀ j, PathLaws.IsTwoSidedBrownianReal (B j) P)
    (hind : iIndepFun B P) (γ : PathLaws.Polymer.SemiDiscrete.InverseTemperature)
    (m : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ))) :
    Measurable (fun ω : Ω => fun i : Fin (m + 1) =>
      (⟨fun t : ℝ≥0 => unitTemperatureRows (fun j => B j ω) γ (i.val + 1) t,
        by fun_prop⟩ : C(ℝ≥0, ℝ))) ∧
    P.map (fun ω : Ω => fun i : Fin (m + 1) =>
      (⟨fun t : ℝ≥0 => unitTemperatureRows (fun j => B j ω) γ (i.val + 1) t,
        by fun_prop⟩ : C(ℝ≥0, ℝ))) = brownianInputLaw m W := by
  -- Reflect the integer row labels before applying the accepted reversed-row law.
  let f : ℤ → ℤ := fun j => (m : ℤ) - j
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    omega
  have h := KPZErgodicity.cgh_finite_ocy_input_law P (fun j => B (f j))
    (fun j => hBmeas (f j)) (fun j => hB (f j)) (hind.precomp hf) γ m W hW
  -- Reversing the reflected labels restores their original order.
  have heq : (fun ω => reversedRows m
      (fun r => unitTemperatureRows (fun j => B (f j) ω) γ (r + 1))) =
      (fun ω : Ω => fun i : Fin (m + 1) =>
        (⟨fun t : ℝ≥0 => unitTemperatureRows (fun j => B j ω) γ (i.val + 1) t,
          by fun_prop⟩ : C(ℝ≥0, ℝ))) := by
    funext ω i
    ext t
    simp only [reversedRows, unitTemperatureRows, ContinuousMap.coe_mk, f]
    congr 2
    congr 1
    omega
  rw [heq] at h
  exact h

private theorem forward_ocy_partition (B : PathLaws.Polymer.SemiDiscrete.Environment)
    (γ : PathLaws.Polymer.SemiDiscrete.InverseTemperature) (m : ℕ) (τ : PositiveTime) :
    ocyPartition m τ (fun i =>
      ⟨fun t : ℝ≥0 => unitTemperatureRows B γ (i.val + 1) t, by fun_prop⟩) =
      (PathLaws.Polymer.SemiDiscrete.zSd (unitTemperatureRows B γ) ⟨1, zero_lt_one⟩
        ⟨(1, (m : ℤ) + 1), by omega⟩ ⟨(0, τ.1), τ.2.le⟩).1 := by
  -- The two forms of BCF `Zsd` integrate over the same ordered jump times.
  unfold ocyPartition zSd
  have h₁ : ((m : ℤ) - 0).toNat = m := by simp
  have h₂ : ((m : ℤ) + 1 - 1).toNat = m := by simp
  dsimp only [Subtype.coe_mk, Prod.fst, Prod.snd]
  rw [h₁, h₂]
  apply setIntegral_congr_fun (isCompact_simplex m 0 τ.1).measurableSet
  intro w hw
  unfold simplexWeight
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have hlo (j : Fin m) : 0 ≤ w j := hw.1.1 j
  have hs : 0 ≤ (Fin.snoc w τ.1 : Fin (m + 1) → ℝ) i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using τ.2.le
    · simpa using hlo j
  have hc : 0 ≤ (Fin.cons 0 w : Fin (m + 1) → ℝ) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using hlo j
  simp only [ocyBrownianEnvironment, ContinuousMap.coe_mk, max_eq_left hs, max_eq_left hc]
  have hj : (Fin.ofNat (m + 1) i.val) = i := by
    apply Fin.ext
    simp
  change unitTemperatureRows B γ ((Fin.ofNat (m + 1) (0 + (i.val : ℤ)).toNat).val + 1)
      ((Fin.snoc w τ.1 : Fin (m + 1) → ℝ) i) -
    unitTemperatureRows B γ ((Fin.ofNat (m + 1) (0 + (i.val : ℤ)).toNat).val + 1)
      ((Fin.cons 0 w : Fin (m + 1) → ℝ) i) =
    unitTemperatureRows B γ (1 + i.val) ((Fin.snoc w τ.1 : Fin (m + 1) → ℝ) i) -
    unitTemperatureRows B γ (1 + i.val) ((Fin.cons 0 w : Fin (m + 1) → ℝ) i)
  have hidx : ((Fin.ofNat (m + 1) (0 + (i.val : ℤ)).toNat).val : ℤ) + 1 =
      1 + (i.val : ℤ) := by
    simp only [zero_add, Int.toNat_natCast, hj]
    ring
  rw [hidx]

/-- The BCF `Zsd` partition is continuous in its finite input paths by
`PathLaws.Polymer.SemiDiscrete.continuous_zSd_provider`. -/
theorem continuous_ocyPartition (m : ℕ) (τ : PositiveTime) :
    Continuous (ocyPartition m τ) := by
  let clamp : C(ℝ, ℝ≥0) := ⟨fun t => ⟨max t 0, le_max_right _ _⟩,
    (continuous_id.max continuous_const).subtype_mk _⟩
  have henv : Continuous (ocyBrownianEnvironment m) := by
    apply continuous_pi
    intro j
    change Continuous (fun B : InputPaths m => (B (Fin.ofNat (m + 1) j.toNat)).comp clamp)
    exact clamp.continuous_precomp.comp (continuous_apply _)
  have hz := continuous_zSd_provider ⟨(0, (m : ℤ)), by positivity⟩
  change Continuous (fun B : InputPaths m =>
    (zSd (ocyBrownianEnvironment m B) ⟨1, zero_lt_one⟩
      ⟨(0, (m : ℤ)), by positivity⟩ ⟨(0, τ.1), τ.2.le⟩).1)
  exact hz.comp (henv.prodMk (continuous_const.prodMk continuous_const))

/-- The positive-argument BCF Laplace test in `usec3` is integrable under
the finite Brownian input law. -/
theorem integrable_ocy_laplace (d S : PositiveTime) (m : ℕ) :
    Integrable (fun B : InputPaths m => Real.exp
      (-(bcfArgument d S m : ℝ) * ocyPartition m (bcfTime d m) B))
      (brownianInputLaw m PathLaws.DL.standardWienerPathLaw) := by
  have hc : Continuous (fun B : InputPaths m => Real.exp
      (-(bcfArgument d S m : ℝ) * ocyPartition m (bcfTime d m) B)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_ocyPartition m _))
  apply Integrable.mono' (integrable_const (1 : ℝ)) hc.aestronglyMeasurable
  filter_upwards [] with B
  have hz : 0 ≤ ocyPartition m (bcfTime d m) B := by
    exact zSd_nonneg_provider _ _ _ _
  have harg : 0 ≤ (bcfArgument d S m : ℝ) := (bcfArgument d S m).2.le
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr harg) hz)

private theorem originShe_nonneg_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : PositiveTime) :
    ∀ᵐ ω ∂P, 0 ≤ originShe d (Z ω) := by
  filter_upwards [GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ] with ω hω
  change 0 ≤ GreensCDRP.heat (d.1 - 0) (0 - 0) *
    Z ω (⟨(0, 0, d.1, 0), d.2.le⟩, 1)
  exact mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr d.2) _).le
    (hω 0 0 d.1 0 1 d.2.le).le

/-- The limiting positive-argument Laplace test is integrable, as used in
BCF `usec3`. -/
theorem integrable_she_laplace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d S : PositiveTime) :
    Integrable (fun ω => Real.exp (-S.1 * Real.exp (d.1 / 24) * originShe d (Z ω))) P := by
  -- The fixed physical kernel is a measurable heat factor times a field evaluation.
  have hm : Measurable (fun ω => originShe d (Z ω)) := by
    change Measurable (fun ω => GreensCDRP.heat (d.1 - 0) (0 - 0) *
      Z ω (⟨(0, 0, d.1, 0), d.2.le⟩, 1))
    exact measurable_const.mul ((ContinuousMap.measurable_eval _).comp hZ.1)
  have hf : Measurable (fun ω => Real.exp
      (-S.1 * Real.exp (d.1 / 24) * originShe d (Z ω))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hm)
  apply Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable
  -- Positivity of the normalized field and heat kernel bounds the test by one.
  filter_upwards [originShe_nonneg_ae P W hW Z hZ d] with ω hz
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr S.2.le) (Real.exp_pos _).le) hz

/-- H `thm:OCYtoSHE`: the adjusted-temperature coupling converges in
distribution to the given unit-temperature Green field at the origin. -/
private theorem exists_adjusted_ocy_coupling
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : PositiveTime) :
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      (∀ k r, Measurable (B k r)) ∧
      (∀ k r, PathLaws.IsTwoSidedBrownianReal (B k r) P) ∧
      (∀ k, iIndepFun (B k) P) ∧
      TendstoInDistribution (fun k ω =>
        KPZHorizon.scaledOcyKernel (fun r => B k r ω) (ocyAdjustedTemperature d k) k
          ⟨(0, 0, d.1, 0), d.2⟩) atTop (fun ω => originShe d (Z ω)) (fun _ => P) P := by
  -- Apply the coupling at the adjusted temperature sequence.
  obtain ⟨_, _, B, hmB, hB, hiB, _, _, Z₀, hZ₀, _, _,
    _, _, _, _, _, _, hseries⟩ :=
    KPZHorizon.exists_ocy_scaling_coupling_provider P W hW 1 zero_lt_one
      (ocyAdjustedTemperature d) (ocy_adjusted_temperature_tendsto d)
  -- Uniqueness on the shared noise identifies the limiting Green field.
  have heq := GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise Ω P W hW Z₀ Z hZ₀ hZ
  have horigin : (fun ω => originShe d (Z₀ ω)) =ᵐ[P] (fun ω => originShe d (Z ω)) := by
    filter_upwards [heq] with ω hω
    rw [hω]
  exact ⟨B, hmB, hB, hiB, ((hseries ⟨(0, 0, d.1, 0), d.2⟩).2.2.2.2.2).congr
    (fun _ => Filter.EventuallyEq.rfl) horigin⟩

/-- H `ZNshort` and BCF `scalinglimit`: at the origin, the adjusted
scaled kernel is the unit-temperature simplex partition at the BCF time. -/
theorem adjusted_ocy_kernel_eq_partition
    (B : PathLaws.Polymer.SemiDiscrete.Environment) (d : PositiveTime) (k : ℕ+) :
    KPZHorizon.scaledOcyKernel B (ocyAdjustedTemperature d k) k
        ⟨(0, 0, (d : ℝ), 0), d.2⟩ =
      KPZHorizon.ocyScalingPrefactor k (ocyAdjustedTemperature d k) 0 d 0 0 *
        (PathLaws.Polymer.SemiDiscrete.zSd
          (unitTemperatureRows B (ocyAdjustedTemperature d k)) ⟨1, zero_lt_one⟩
          ⟨(1, (ocyJumpCount k d : ℤ) + 1), by omega⟩
          ⟨(0, (bcfTime d (ocyJumpCount k d) : ℝ)),
            (bcfTime d (ocyJumpCount k d)).2.le⟩).1 /
        ((ocyAdjustedTemperature d k).1 ^ 2) ^ ocyJumpCount k d := by
  -- Zero belongs to the top-curve domain because the physical duration is positive.
  have hx : (0 : ℝ) ∈ ocyTopDomain k d := by
    change 0 < KPZHorizon.ocyBrownianCoordinate k d ((d : ℝ) ^ (2 / 3 : ℝ) * 0)
    simp only [mul_zero, KPZHorizon.ocyBrownianCoordinate, zero_mul, add_zero]
    exact mul_pos d.2 (by positivity)
  have h := (scaled_ocy_kernel_unit_temperature_reparametrization B
    (ocyAdjustedTemperature d k) k d ⟨0, hx⟩).2
  -- The adjusted temperature sends the scaled endpoint to the BCF time.
  have ht : (ocyAdjustedTemperature d k).1 ^ 2 *
      KPZHorizon.ocyBrownianCoordinate k d ((d : ℝ) ^ (2 / 3 : ℝ) * 0) =
      (bcfTime d (ocyJumpCount k d) : ℝ) := by
    simp only [mul_zero, KPZHorizon.ocyBrownianCoordinate, zero_mul, add_zero,
      ocy_adjusted_temperature_duration, bcfTime]
  have he : (⟨(0, (ocyAdjustedTemperature d k).1 ^ 2 *
      KPZHorizon.ocyBrownianCoordinate k d ((d : ℝ) ^ (2 / 3 : ℝ) * 0)),
      (mul_pos (sq_pos_of_pos (ocyAdjustedTemperature d k).2) hx).le⟩ :
      PathLaws.Polymer.SemiDiscrete.OrderedEndpoints) =
      ⟨(0, (bcfTime d (ocyJumpCount k d) : ℝ)),
        (bcfTime d (ocyJumpCount k d)).2.le⟩ := by
    apply Subtype.ext
    simp only [Prod.mk.injEq, true_and]
    exact ht
  simp only [Subtype.coe_mk, mul_zero] at h
  have hz := congrArg (fun e : PathLaws.Polymer.SemiDiscrete.OrderedEndpoints =>
    (PathLaws.Polymer.SemiDiscrete.zSd (unitTemperatureRows B (ocyAdjustedTemperature d k))
      ⟨1, zero_lt_one⟩ ⟨(1, (ocyJumpCount k d : ℤ) + 1), by omega⟩ e).1) he
  rw [hz] at h
  exact h

/-- H `ZNshort` and BCF `scalinglimit`: the origin kernel is the
forward-row OCY partition with its prefactor and Jacobian. -/
theorem adjusted_ocy_kernel_eq_ocyPartition
    (B : Environment) (d : PositiveTime) (k : ℕ+) :
    KPZHorizon.scaledOcyKernel B (ocyAdjustedTemperature d k) k
        ⟨(0, 0, (d : ℝ), 0), d.2⟩ =
      KPZHorizon.ocyScalingPrefactor k (ocyAdjustedTemperature d k) 0 d 0 0 *
        ocyPartition (ocyJumpCount k d) (bcfTime d (ocyJumpCount k d))
          (fun i => ⟨fun t : ℝ≥0 =>
            unitTemperatureRows B (ocyAdjustedTemperature d k) (i.val + 1) t,
            by fun_prop⟩) /
        ((ocyAdjustedTemperature d k).1 ^ 2) ^ ocyJumpCount k d := by
  -- Match the OCY integral to the unit-temperature simplex before substituting.
  rw [forward_ocy_partition]
  exact adjusted_ocy_kernel_eq_partition B d k

/-- The proof plan's Horizon-to-BCF normalization calculation, including the
simplex Jacobian, gives the rank-rounding correction for the target
normalization in BCF `scalinglimit`. -/
theorem ocy_prefactor_normalization (d : PositiveTime) (k : ℕ+) :
    KPZHorizon.ocyScalingPrefactor k (ocyAdjustedTemperature d k) 0 d 0 0 *
      bcfNormalization d (ocyJumpCount k d) /
        ((ocyAdjustedTemperature d k).1 ^ 2) ^ ocyJumpCount k d =
      Real.sqrt (((ocyJumpCount k d : ℝ) + 1) / ((d : ℝ) * (k : ℝ))) *
        Real.exp (((ocyJumpCount k d : ℝ) + 1 - (d : ℝ) * (k : ℝ)) +
          ((ocyJumpCount k d : ℝ) + 1) *
            Real.log (((d : ℝ) * (k : ℝ)) / ((ocyJumpCount k d : ℝ) + 1))) := by
  let m := ocyJumpCount k d
  let n : ℝ := (m : ℝ) + 1
  let l : ℝ := (d : ℝ) * (k : ℝ)
  let a : ℝ := (ocyAdjustedTemperature d k).1 ^ 2
  let t : ℝ := (bcfTime d m : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hl : 0 < l := by dsimp [l]; exact mul_pos d.2 (by positivity)
  have ha : 0 < a := sq_pos_of_pos (ocyAdjustedTemperature d k).2
  have ht : t = a * l := by
    dsimp [t, a, l, bcfTime, m]
    exact (ocy_adjusted_temperature_duration d k).symm
  have hs : a * Real.sqrt (k : ℝ) = Real.sqrt (n / l) := by
    simpa only [a, n, l, m] using ocy_adjusted_temperature_square d k
  -- Cancel the time term in the two exponential prefactors.
  have he : Real.exp (-(k : ℝ) * (1 + a / 2) * (d : ℝ)) *
      Real.exp (n + t / 2) = Real.exp (n - l) := by
    rw [← Real.exp_add]
    congr 1
    rw [ht]
    dsimp [l]
    ring
  -- The extra power of the dilated time cancels the simplex Jacobian.
  have hp : (t / n) ^ (m + 1) / a ^ m = a * (l / n) ^ (m + 1) := by
    rw [ht, mul_div_assoc, mul_pow, pow_succ]
    field_simp [ne_of_gt ha]
  have hr : 0 < l / n := div_pos hl hn
  have hlog : Real.exp ((n - l) + n * Real.log (l / n)) =
      Real.exp (n - l) * (l / n) ^ (m + 1) := by
    rw [Real.exp_add]
    congr 1
    have hnm : n = ((m + 1 : ℕ) : ℝ) := by simp [n]
    rw [hnm]
    rw [Real.exp_nat_mul, Real.exp_log (by rw [← hnm]; exact hr)]
  -- Assemble the rank ratio, exponential term, and powers.
  simp only [KPZHorizon.ocyScalingPrefactor, bcfNormalization, sub_zero, sub_self,
    mul_zero]
  change Real.sqrt (k : ℝ) * Real.exp (-(k : ℝ) * (1 + a / 2) * (d : ℝ)) *
    (Real.exp (n + t / 2) * (t / n) ^ (m + 1)) / a ^ m =
      Real.sqrt (n / l) * Real.exp ((n - l) + n * Real.log (l / n))
  rw [hlog, ← hs, ← he]
  calc
    _ = Real.sqrt (k : ℝ) *
        (Real.exp (-(k : ℝ) * (1 + a / 2) * (d : ℝ)) * Real.exp (n + t / 2)) *
          ((t / n) ^ (m + 1) / a ^ m) := by ring
    _ = _ := by rw [hp]; ring

/-- The proof plan's Horizon-to-BCF normalization calculation, including the
simplex Jacobian, shows that the ratio to the target normalization in BCF
`scalinglimit` tends to one. -/
theorem ocy_prefactor_normalization_tendsto (d : PositiveTime) :
    Tendsto (fun k : ℕ+ =>
      KPZHorizon.ocyScalingPrefactor k (ocyAdjustedTemperature d k) 0 d 0 0 *
        bcfNormalization d (ocyJumpCount k d) /
          ((ocyAdjustedTemperature d k).1 ^ 2) ^ ocyJumpCount k d) atTop (𝓝 1) := by
  -- The exact identity leaves only the previously controlled rounding error.
  simp_rw [ocy_prefactor_normalization]
  exact ocy_normalization_correction_tendsto d

private theorem bcfNormalization_pos (d : PositiveTime) (N : ℕ) :
    0 < bcfNormalization d N :=
  mul_pos (Real.exp_pos _) (pow_pos (div_pos (bcfTime d N).2 (by positivity)) _)

/-- BCF `scalinglimit` and `usec3` on the ranks sampled by the accepted
Horizon coupling. The index `k` is the Horizon refinement and
`ocyJumpCount k d + 1` is the BCF rank. -/
theorem ocy_laplace_tendsto_she
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d S : PositiveTime) :
    let f := fun ω => Real.exp (-S.1 * Real.exp (d.1 / 24) * originShe d (Z ω))
    let N := fun k : ℕ+ => ocyJumpCount k d
    let fₖ := fun (k : ℕ+) (B : InputPaths (N k)) => Real.exp
      (-(bcfArgument d S (N k) : ℝ) * ocyPartition (N k) (bcfTime d (N k)) B)
    Integrable f P ∧
    (∀ k, Integrable (fₖ k) (brownianInputLaw (N k) PathLaws.DL.standardWienerPathLaw)) ∧
    Tendsto (fun k : ℕ+ => ∫ B, fₖ k B ∂(brownianInputLaw (N k)
      PathLaws.DL.standardWienerPathLaw)) atTop (𝓝 (∫ ω, f ω ∂P)) := by
  intro f N fₖ
  -- Both positive-argument Laplace tests are integrable.
  have hf := integrable_she_laplace P W hW Z hZ d S
  have hfₖ (k : ℕ+) := integrable_ocy_laplace d S (N k)
  refine ⟨hf, hfₖ, ?_⟩
  obtain ⟨B, hBmeas, hB, hBind, hkernel⟩ := exists_adjusted_ocy_coupling P W hW Z hZ d
  let γ := ocyAdjustedTemperature d
  let rows (k : ℕ+) (ω : Ω) : InputPaths (N k) := fun i =>
    ⟨fun t : ℝ≥0 => unitTemperatureRows (fun j => B k j ω) (γ k) (i.val + 1) t, by fun_prop⟩
  -- Pull the finite BCF expectations back to the common white-noise space.
  have hrowlaw (k : ℕ+) := forward_ocy_input_law P (B k) (hBmeas k) (hB k) (hBind k)
    (γ k) (N k) PathLaws.DL.standardWienerPathLaw PathLaws.DL.standardWienerPathLaw_isBrownian
  have hmap (k : ℕ+) :
      (∫ V, fₖ k V ∂(brownianInputLaw (N k) PathLaws.DL.standardWienerPathLaw)) =
        ∫ ω, fₖ k (rows k ω) ∂P := by
    have hlaw : P.map (rows k) = brownianInputLaw (N k) PathLaws.DL.standardWienerPathLaw :=
      (hrowlaw k).2
    rw [← hlaw]
    exact integral_map (hrowlaw k).1.aemeasurable (hlaw.symm ▸ (hfₖ k).1)
  let K (k : ℕ+) (ω : Ω) :=
    KPZHorizon.scaledOcyKernel (fun j => B k j ω) (γ k) k ⟨(0, 0, d.1, 0), d.2⟩
  let R (k : ℕ+) := KPZHorizon.ocyScalingPrefactor k (γ k) 0 d 0 0 *
    bcfNormalization d (N k) / ((γ k).1 ^ 2) ^ N k
  let X (k : ℕ+) (ω : Ω) :=
    ocyPartition (N k) (bcfTime d (N k)) (rows k ω) / bcfNormalization d (N k)
  -- Replacing the Horizon prefactor by the BCF normalization divides the kernel by R.
  have hK (k : ℕ+) (ω : Ω) : K k ω = R k * X k ω := by
    change KPZHorizon.scaledOcyKernel (fun j => B k j ω) (γ k) k ⟨(0, 0, d.1, 0), d.2⟩ = _
    rw [adjusted_ocy_kernel_eq_ocyPartition]
    dsimp only [R, X, rows, γ, N]
    field_simp [(bcfNormalization_pos d (ocyJumpCount k d)).ne']
  have hRpos (k : ℕ+) : 0 < R k :=
    div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))
      (bcfNormalization_pos d (N k))) (pow_pos (sq_pos_of_pos (γ k).2) _)
  have hR : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using (ocy_prefactor_normalization_tendsto d).inv₀ one_ne_zero
  -- The deterministic reciprocal correction converges in probability because it tends to one.
  have hRprob : TendstoInMeasure P (fun k (_ : Ω) => (R k)⁻¹) atTop (fun _ => 1) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hdist := Metric.tendsto_nhds.mp hR ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdist] with k hk
    simp [not_le.mpr hk]
  -- Slutsky's theorem transfers the coupled limit to the BCF-normalized partition.
  have hscaled := hkernel.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd)
    hRprob (fun _ => aemeasurable_const)
  have hX : TendstoInDistribution X atTop (fun ω => originShe d (Z ω)) (fun _ => P) P := by
    refine hscaled.congr (fun k => Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall fun ω => mul_one _)
    change K k ω * (R k)⁻¹ = X k ω
    rw [hK, mul_comm (R k) (X k ω), mul_assoc, mul_inv_cancel₀ (hRpos k).ne', mul_one]
  -- Extend the Laplace test from the nonnegative half-line to a bounded continuous test.
  let c := S.1 * Real.exp (d.1 / 24)
  have hc : 0 < c := mul_pos S.2 (Real.exp_pos _)
  let g (x : ℝ) := Real.exp (-c * max x 0)
  have hg : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))
  have hg₁ (x : ℝ) : g x ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (le_max_right _ _))
  let test : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ 1 (by
    intro x y
    change dist (g x) (g y) ≤ 1
    rw [Real.dist_eq, abs_le]
    have hx := hg₁ x
    have hy := hg₁ y
    have hx₀ : 0 < g x := Real.exp_pos _
    have hy₀ : 0 < g y := Real.exp_pos _
    constructor <;> linarith only [hx, hy, hx₀, hy₀])
  have htest :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hX.forall_aemeasurable hX.aemeasurable_limit).mp hX test
  -- On the supports of the laws the test agrees with the original exponential.
  have hfinite (k : ℕ+) : (∫ ω, test (X k ω) ∂P) = ∫ ω, fₖ k (rows k ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [] with ω
    have hpos : 0 ≤ X k ω := div_nonneg (zSd_nonneg_provider _ _ _ _)
      (bcfNormalization_pos d (N k)).le
    change Real.exp (-c * max (X k ω) 0) = _
    rw [max_eq_left hpos]
    apply congrArg Real.exp
    change -c * (_ / bcfNormalization d (N k)) = -(c / bcfNormalization d (N k)) * _
    ring
  have hlimit : (∫ ω, test (originShe d (Z ω)) ∂P) = ∫ ω, f ω ∂P := by
    apply integral_congr_ae
    filter_upwards [originShe_nonneg_ae P W hW Z hZ d] with ω hω
    change Real.exp (-c * max (originShe d (Z ω)) 0) = _
    rw [max_eq_left hω]
    simp only [f, c, neg_mul]
  simpa only [hfinite, hlimit, hmap] using htest

end KPZErgodicity.GridTail
end
