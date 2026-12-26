module

public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericDeviationLimsup
public import KPZErgodicity.Frozen.Main.UnboundedSpeedSupport.GenericSeparatedIncrementInf
public import KPZErgodicity.Frozen.Main.UnboundedSpeedSupport.GenericSpatialScalingFilter
public import KPZErgodicity.Frozen.Main.UnboundedSpeedSupport.HasUnboundedRightSpeedSupport
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedEssentialSup
public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedEssentialInf
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
public import KPZErgodicity.Main.Provider.GreenShape.GreenShape
public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape
public import KPZErgodicity.Main.StationaryPolymerDeviations.InfiniteSideAux

@[expose] public section

namespace KPZErgodicity

universe u

open MeasureTheory Filter
open scoped ENNReal Topology

private def greenShapeAtOriginEvent (K : ℕ) :
    Set C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) :=
  {G | ∀ (t : AppendixC.PositiveReal) (z : ℝ),
    GreensCDRP.heat t.1 (-z) * Real.exp (-t.1 / 24 - (K + |z| + t.1)) ≤
      G ⟨(0, z, t.1, 0), t.2⟩ ∧
    G ⟨(0, z, t.1, 0), t.2⟩ ≤
      GreensCDRP.heat t.1 (-z) * Real.exp (-t.1 / 24 + (K + |z| + t.1))}

private theorem greenShapeAtOriginEvent_measurable (K : ℕ) :
    MeasurableSet (greenShapeAtOriginEvent K) := by
  apply IsClosed.measurableSet
  have heq : greenShapeAtOriginEvent K =
      ⋂ (t : AppendixC.PositiveReal) (z : ℝ),
        {G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) |
          GreensCDRP.heat t.1 (-z) * Real.exp (-t.1 / 24 - (K + |z| + t.1)) ≤
            G ⟨(0, z, t.1, 0), t.2⟩ ∧
          G ⟨(0, z, t.1, 0), t.2⟩ ≤
            GreensCDRP.heat t.1 (-z) * Real.exp (-t.1 / 24 + (K + |z| + t.1))} := by
    ext G
    simp only [greenShapeAtOriginEvent, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  refine isClosed_iInter fun t => isClosed_iInter fun z => ?_
  have he : Continuous (fun G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) =>
      G ⟨(0, z, t.1, 0), t.2⟩) := continuous_eval_const _
  exact (isClosed_le continuous_const he).inter (isClosed_le he continuous_const)

private theorem greenShapeAtOrigin_ae
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ν : Measure AppendixCExtension.Gamma)
    (G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) (hG : Measurable G)
    (hval : ∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
      G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (hlaw : Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
      Measure.map G M.probability) :
    ∀ᵐ γ ∂ν, ∃ K : ℕ, γ.1 ∈ greenShapeAtOriginEvent K := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  have hm : MeasurableSet (⋃ K : ℕ, greenShapeAtOriginEvent K) :=
    MeasurableSet.iUnion greenShapeAtOriginEvent_measurable
  have hshape := green_shape_provider M.probability M.noise M.whiteNoise M.green M.rnField
  -- Transfer the physical Green shape over the entire strict-time Green marginal.
  have hGshape : ∀ᵐ ω ∂M.probability, G ω ∈ ⋃ K : ℕ, greenShapeAtOriginEvent K := by
    filter_upwards [hshape] with ω hω
    obtain ⟨hz, hs⟩ := hω
    obtain ⟨K, _, hK⟩ := greenShapeLogError_le_coordinate_sum ⟨M.green ω, hz⟩
      (hs 1 one_pos) 1 one_pos
    obtain ⟨n, hn⟩ := exists_nat_ge K
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    intro t z
    have hh := hK 0 z t.1 0 t.2.le
    simp only [one_mul, abs_zero, add_zero, abs_of_pos t.2, greenShapeLogError, sub_zero] at hh
    have hh' : |Real.log (GreensCDRP.normalizedGreen (M.green ω) 1 0 z t.1 0 t.2.le) +
        t.1 / 24| ≤ (n : ℝ) + |z| + t.1 := hh.trans (by linarith)
    have hnorm : 0 < GreensCDRP.normalizedGreen (M.green ω) 1 0 z t.1 0 t.2.le :=
      hz ⟨(0, z, t.1, 0), t.2.le⟩
    have ⟨hlo, hhi⟩ := abs_le.mp hh'
    change _ ≤ G ω ⟨(0, z, t.1, 0), t.2⟩ ∧ G ω ⟨(0, z, t.1, 0), t.2⟩ ≤ _
    simp only [hval, AppendixC.green, GreensCDRP.greenFunction, sub_zero, zero_sub]
    constructor
    · apply mul_le_mul_of_nonneg_left _ (GreensCDRP.HeatKernel.heat_pos t.2 _).le
      rw [← Real.exp_log hnorm, Real.exp_le_exp]
      linarith
    · apply mul_le_mul_of_nonneg_left _ (GreensCDRP.HeatKernel.heat_pos t.2 _).le
      rw [← Real.exp_log hnorm, Real.exp_le_exp]
      linarith
  have hνshape : ∀ᵐ γ ∂ν, γ.1 ∈ ⋃ K : ℕ, greenShapeAtOriginEvent K := by
    have hh := (ae_map_iff (p := fun g => g ∈ ⋃ K : ℕ, greenShapeAtOriginEvent K)
      hG.aemeasurable hm).mpr hGshape
    rw [← hlaw] at hh
    exact ae_of_ae_map measurable_fst.aemeasurable hh
  filter_upwards [hνshape] with γ hγ
  exact Set.mem_iUnion.mp hγ

private theorem unboundedRightSpeedSupport_of_essSup_top
    (Q : BackwardPolymerLaw 0) (hSup : genericSpeedEssentialSup 0 Q = ⊤)
    (hfinite : genericSpeedPushforward 0 Q {⊥, ⊤} = 0) :
    has_unbounded_right_speed_support 0 Q := by
  intro a
  let ρ := genericSpeedPushforward 0 Q
  by_contra! hzero
  have himage : ρ (Real.toEReal '' Set.Ioi a) = 0 := by
    have hcomap := Measure.comap_apply Real.toEReal EReal.measurableEmbedding_coe.injective
      (fun _ hs => EReal.measurableEmbedding_coe.measurableSet_image.mpr hs) ρ
      (measurableSet_Ioi (a := a))
    exact hcomap.symm.trans (nonpos_iff_eq_zero.mp hzero)
  have htail : ρ (Set.Ioi (a : EReal)) = 0 := by
    apply nonpos_iff_eq_zero.mp
    have hsub : Set.Ioi (a : EReal) ⊆ (Real.toEReal '' Set.Ioi a) ∪ {⊥, ⊤} := by
      intro v hv
      by_cases h : v ∈ Set.range Real.toEReal
      · obtain ⟨w, rfl⟩ := h
        exact Or.inl ⟨w, EReal.coe_lt_coe_iff.mp hv, rfl⟩
      · exact Or.inr (by simpa only [EReal.range_coe, Set.mem_compl_iff, not_not] using h)
    calc
      _ ≤ ρ ((Real.toEReal '' Set.Ioi a) ∪ {⊥, ⊤}) := measure_mono hsub
      _ ≤ ρ (Real.toEReal '' Set.Ioi a) + ρ {⊥, ⊤} := measure_union_le _ _
      _ = 0 := by rw [himage, hfinite, add_zero]
  have hae : ∀ᵐ v ∂ρ, v ≤ (a : EReal) := by
    rw [ae_iff]
    simpa only [not_le, Set.Ioi] using htail
  have hle : genericSpeedEssentialSup 0 Q ≤ (a : EReal) := essSup_le_of_ae_le _ hae
  rw [hSup] at hle
  exact (EReal.coe_lt_top a).not_ge hle

private theorem oneCoordinateWithDensity (f : ℝ → ℝ≥0∞) :
    Measure.map (fun u : Fin 1 → ℝ => u 0)
      (volume.withDensity fun u : Fin 1 → ℝ => f (u 0)) = volume.withDensity f := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hp : MeasurePreserving e volume volume := volume_preserving_piUnique _
  ext A hA
  change (Measure.map e (volume.withDensity fun u => f (e u))) A = _
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA]
  exact hp.setLIntegral_comp_preimage_emb e.measurableEmbedding f A

private theorem genericPolymer_oneTime_mesh
    (γ : AppendixCExtension.Gamma) (t : AppendixC.PositiveReal)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q) :
    (Q t.1 0).toMeasure.map (fun X => fun _ : Fin 1 => X ⟨0, t.2.le⟩) =
      volume.withDensity (fun u => ENNReal.ofReal (genericPolymerDensity γ 0 t.1 t.2 (u 0) 0)) := by
  let τ : Fin 2 → Set.Iic t.1 := ![⟨0, t.2.le⟩, ⟨t.1, le_rfl⟩]
  have hτ : StrictMono τ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [τ]
    exact t.2
  have hm := (hQ t.1 0).2 1 τ hτ (by rfl)
  -- The one-step mesh density is the law of the starting point.
  have heq : (fun (X : BackwardPolymerPath t.1) (i : Fin 1) => X (τ i.castSucc)) =
      (fun X _ => X ⟨0, t.2.le⟩) := by
    funext X i
    fin_cases i
    rfl
  rw [← heq, hm]
  apply congrArg (volume.withDensity (α := Fin 1 → ℝ))
  funext u
  simp only [genericPolymerMeshDensity, Fin.prod_univ_one]
  rfl

private theorem genericPolymer_oneTime_at_zero
    (γ : AppendixCExtension.Gamma) (t : AppendixC.PositiveReal)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q) :
    (Q t.1 0).toMeasure.map (fun X => X ⟨0, t.2.le⟩) =
      volume.withDensity (fun z => ENNReal.ofReal (genericPolymerDensity γ 0 t.1 t.2 z 0)) := by
  have hm := genericPolymer_oneTime_mesh γ t Q hQ
  have heval : Measurable (fun X : BackwardPolymerPath t.1 =>
      fun _ : Fin 1 => X ⟨0, t.2.le⟩) :=
    Measurable.of_eval (fun _ => ContinuousMap.measurable_eval _)
  let eval := fun X : BackwardPolymerPath t.1 => X ⟨0, t.2.le⟩
  let evalFin := fun X : BackwardPolymerPath t.1 => fun _ : Fin 1 => eval X
  let coord := fun u : Fin 1 → ℝ => u 0
  let d := fun z : ℝ => ENNReal.ofReal (genericPolymerDensity γ 0 t.1 t.2 z 0)
  change (Q t.1 0).toMeasure.map eval = volume.withDensity d
  change (Q t.1 0).toMeasure.map evalFin = volume.withDensity (d ∘ coord) at hm
  calc
    _ = ((Q t.1 0).toMeasure.map evalFin).map coord :=
      (Measure.map_map (measurable_pi_apply (0 : Fin 1)) heval).symm
    _ = (volume.withDensity (d ∘ coord)).map coord := congrArg (Measure.map coord) hm
    _ = _ := oneCoordinateWithDensity d

private theorem oneTimeMass_eq_integral
    (γ : AppendixCExtension.Gamma) (t : AppendixC.PositiveReal)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (hi : Integrable (fun z => genericPolymerDensity γ 0 t.1 t.2 z 0) volume)
    (hp : ∀ z, 0 ≤ genericPolymerDensity γ 0 t.1 t.2 z 0)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (Q t.1 0).toMeasure ((fun X : BackwardPolymerPath t.1 => X ⟨0, t.2.le⟩) ⁻¹' A) =
      ENNReal.ofReal (∫ z in A, genericPolymerDensity γ 0 t.1 t.2 z 0) := by
  rw [← Measure.map_apply (ContinuousMap.measurable_eval _) hA,
    genericPolymer_oneTime_at_zero γ t Q hQ, withDensity_apply _ hA,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hp)]

private theorem scaled_density_comparison
    (γ : AppendixCExtension.Gamma) (K : ℕ) (hK : γ.1 ∈ greenShapeAtOriginEvent K)
    (t : AppendixC.PositiveReal) (ht : 1 ≤ t.1) (b c x y : ℝ)
    (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc (2 * b) (2 * b + 1))
    (hinc : c + (2*b+1)^2 / 2 + 2*(K : ℝ) + 3*b + 3 ≤
      genericScaledSpatialIncrement γ t x y)
    (hcoc : ∀ z, genericCocycle γ t.1 0 0 0 + genericCocycle γ 0 0 0 z =
      genericCocycle γ t.1 0 0 z) :
    genericPolymerDensity γ 0 t.1 t.2 (t.1*x) 0 ≤
      Real.exp (-c*t.1) * genericPolymerDensity γ 0 t.1 t.2 (t.1*y) 0 := by
  have hb : 0 ≤ b := hx.1.trans hx.2
  have hy0 : 0 ≤ y := (mul_nonneg (by norm_num) hb).trans hy.1
  have hsq : y^2 ≤ (2*b+1)^2 :=
    sq_le_sq' (by linarith [hy0]) hy.2
  have hxd : |t.1*x| = t.1*x := abs_of_nonneg (mul_nonneg t.2.le hx.1)
  have hyd : |t.1*y| = t.1*y := abs_of_nonneg (mul_nonneg t.2.le hy0)
  have hupper := (hK t (t.1*x)).2
  have hlower := (hK t (t.1*y)).1
  rw [hxd] at hupper
  rw [hyd] at hlower
  have hheat (z : ℝ) :
      GreensCDRP.heat t.1 (-(t.1*z)) =
        (Real.sqrt (2 * Real.pi * t.1))⁻¹ * Real.exp (-(t.1 * (z^2/2))) := by
    rw [GreensCDRP.HeatKernel.heat_eq_of_pos t.2]
    congr 2
    field_simp
  rw [hheat] at hupper hlower
  -- Compare the two exponents after cancelling the common Green and cocycle terms.
  have hi := (le_div_iff₀ t.2).mp hinc
  have hcoord : (K : ℝ) + t.1*x + t.1 + (K : ℝ) + t.1*y + t.1 ≤
      t.1 * (2*(K : ℝ) + 3*b + 3) := by
    have hKt : (K : ℝ) ≤ t.1*K := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
    linarith only [hKt, mul_le_mul_of_nonneg_left hx.2 t.2.le,
      mul_le_mul_of_nonneg_left hy.2 t.2.le]
  have hquad : t.1*(y^2/2) - t.1*(x^2/2) ≤ t.1*((2*b+1)^2/2) := by
    linarith only [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num : (0:ℝ) ≤ 2)) t.2.le,
      mul_nonneg t.2.le (div_nonneg (sq_nonneg x) (by norm_num : (0:ℝ) ≤ 2))]
  have hexp :
      -(t.1*(x^2/2)) + (-t.1/24 + (K + t.1*x + t.1)) +
          genericCocycle γ t.1 0 0 (t.1*x) ≤
        -c*t.1 + (-(t.1*(y^2/2)) + (-t.1/24 - (K + t.1*y + t.1)) +
          genericCocycle γ t.1 0 0 (t.1*y)) := by
    nlinarith only [hi, hcoord, hquad, hcoc (t.1*x), hcoc (t.1*y)]
  let d := (Real.sqrt (2 * Real.pi * t.1))⁻¹
  have hd : 0 ≤ d := by dsimp [d]; positivity
  simp only [genericPolymerDensity, genericRecoveryIntegrand, genericGreen]
  calc
    _ ≤ d * Real.exp (-(t.1*(x^2/2)) + (-t.1/24 + (K + t.1*x + t.1)) +
        genericCocycle γ t.1 0 0 (t.1*x)) := by
      rw [Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hupper (Real.exp_pos _).le
    _ ≤ d * Real.exp (-c*t.1 + (-(t.1*(y^2/2)) + (-t.1/24 - (K + t.1*y + t.1)) +
        genericCocycle γ t.1 0 0 (t.1*y))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hd
    _ ≤ _ := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
      calc
        _ = Real.exp (-c*t.1) * (((d * Real.exp (-(t.1*(y^2/2)))) *
            Real.exp (-t.1/24 - (K + t.1*y + t.1))) *
            Real.exp (genericCocycle γ t.1 0 0 (t.1*y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlower (Real.exp_pos _).le) (Real.exp_pos _).le

private theorem intervalMass_le_of_density_comparison
    (γ : AppendixCExtension.Gamma) (t : AppendixC.PositiveReal)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (b c : ℝ) (hb : 0 < b)
    (hi : Integrable (fun z => genericPolymerDensity γ 0 t.1 t.2 z 0) volume)
    (hp : ∀ z, 0 ≤ genericPolymerDensity γ 0 t.1 t.2 z 0)
    (hcomp : ∀ x ∈ Set.Icc 0 b, ∀ y ∈ Set.Icc (2*b) (2*b+1),
      genericPolymerDensity γ 0 t.1 t.2 (t.1*x) 0 ≤
        Real.exp (-c*t.1) * genericPolymerDensity γ 0 t.1 t.2 (t.1*y) 0) :
    genericVelocityIntervalMass Q t 0 b ≤ ENNReal.ofReal (b * Real.exp (-c*t.1)) := by
  let f := fun z => genericPolymerDensity γ 0 t.1 t.2 z 0
  let A := Set.Icc 0 (b*t.1)
  let B := Set.Icc (2*b*t.1) ((2*b+1)*t.1)
  have hA : MeasurableSet A := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Icc
  have hlengthA : volume.real A = b*t.1 := by
    rw [Real.volume_real_Icc_of_le (mul_nonneg hb.le t.2.le), sub_zero]
  have hlengthB : volume.real B = t.1 := by
    rw [Real.volume_real_Icc_of_le (mul_le_mul_of_nonneg_right (by linarith) t.2.le)]
    ring
  have hBmass : (∫ w in B, f w) ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [← oneTimeMass_eq_integral γ t Q hQ hi hp B hB, ENNReal.ofReal_one]
    exact prob_le_one
  -- Integrate the pointwise comparison first over the separated interval,
  -- then over the numerator interval. Their lengths have ratio b.
  have hpoint (z : ℝ) (hz : z ∈ A) : f z * t.1 ≤ Real.exp (-c*t.1) := by
    have hx : z / t.1 ∈ Set.Icc 0 b :=
      ⟨div_nonneg hz.1 t.2.le, (div_le_iff₀ t.2).mpr hz.2⟩
    have hh (w : ℝ) (hw : w ∈ B) : f z ≤ Real.exp (-c*t.1) * f w := by
      have hy : w / t.1 ∈ Set.Icc (2*b) (2*b+1) :=
        ⟨(le_div_iff₀ t.2).mpr hw.1, (div_le_iff₀ t.2).mpr hw.2⟩
      simpa only [mul_div_cancel₀ _ t.2.ne'] using hcomp _ hx _ hy
    have hfin : volume B ≠ ∞ := by dsimp [B]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have h := setIntegral_mono_on (integrableOn_const hfin)
      (hi.integrableOn.const_mul (Real.exp (-c*t.1))) hB hh
    rw [setIntegral_const, hlengthB, smul_eq_mul, integral_const_mul] at h
    calc
      f z * t.1 = t.1 * f z := mul_comm _ _
      _ ≤ Real.exp (-c*t.1) * (∫ w in B, f w) := h
      _ ≤ Real.exp (-c*t.1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hBmass (Real.exp_pos _).le
  have hbound : (∫ z in A, f z) ≤ b * Real.exp (-c*t.1) := by
    have hfin : volume A ≠ ∞ := by dsimp [A]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hm := setIntegral_mono_on hi.integrableOn (integrableOn_const hfin) hA
      (fun z hz => (le_div_iff₀ t.2).mpr (hpoint z hz))
    rw [setIntegral_const, hlengthA, smul_eq_mul] at hm
    have heq : b*t.1 * (Real.exp (-c*t.1) / t.1) = b * Real.exp (-c*t.1) := by
      field_simp [t.2.ne']
    rwa [heq] at hm
  have hmass := oneTimeMass_eq_integral γ t Q hQ hi hp A hA
  change (Q t.1 0).toMeasure (genericVelocityInterval t 0 b) ≤ _
  have heq : genericVelocityInterval t 0 b =
      (fun X : BackwardPolymerPath t.1 => X ⟨0, t.2.le⟩) ⁻¹' A := by
    ext X
    simp only [genericVelocityInterval, Set.mem_ofPred_eq, Set.mem_preimage, A, Set.mem_Icc, zero_mul]
  rw [heq, hmass]
  exact ENNReal.ofReal_le_ofReal hbound

private theorem genericDeviationLimsup_eq_bot_of_separation
    (γ : AppendixCExtension.Gamma) (K : ℕ) (hK : γ.1 ∈ greenShapeAtOriginEvent K)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (b : ℝ) (hb : 0 < b)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (hcoc : ∀ r x s y t z : ℝ, genericCocycle γ r x s y + genericCocycle γ s y t z =
      genericCocycle γ r x t z)
    (hi : ∀ (s x r t y : ℝ) (hrt : r < t),
      Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume)
    (hsep : Tendsto (genericSeparatedIncrementInf γ b) genericSpatialScalingFilter (𝓝 ⊤)) :
    genericDeviationLimsup Q 0 b = ⊥ := by
  apply eq_bot_iff.mpr
  by_contra! hrate
  obtain ⟨R, _, hR'⟩ := EReal.exists_between_coe_real hrate
  apply hR'.not_ge
  unfold genericDeviationLimsup
  refine limsup_le_of_le isCobounded_le_of_bot ?_
  let c := -R + |Real.log b|
  let C := c + (2*b+1)^2/2 + 2*(K : ℝ) + 3*b + 3
  -- The separated increment clears the compact shape error at every prescribed rate.
  have hlarge : ∀ᶠ t : AppendixC.PositiveReal in genericDeviationTimeFilter, 1 ≤ t.1 :=
    tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))
  have hgap : ∀ᶠ t in genericDeviationTimeFilter, (C : EReal) < genericSeparatedIncrementInf γ b t :=
    (tendsto_order.mp hsep).1 _ (EReal.coe_lt_top C)
  filter_upwards [hlarge, hgap] with t ht hgap
  have hcomparison (x : ℝ) (hx : x ∈ Set.Icc 0 b)
      (y : ℝ) (hy : y ∈ Set.Icc (2*b) (2*b+1)) :
      genericPolymerDensity γ 0 t.1 t.2 (t.1*x) 0 ≤
        Real.exp (-c*t.1) * genericPolymerDensity γ 0 t.1 t.2 (t.1*y) 0 := by
    have hp : (x, y) ∈ genericSeparatedSpatialRegion b := ⟨hx.1, hx.2, hy.1⟩
    have hle : (C : EReal) ≤ (genericScaledSpatialIncrement γ t x y : EReal) :=
      hgap.le.trans (iInf_le (fun p : genericSeparatedSpatialRegion b => (genericScaledSpatialIncrement γ t p.1.1 p.1.2 : EReal)) ⟨(x, y), hp⟩)
    exact scaled_density_comparison γ K hK t ht b c x y hx hy
      (EReal.coe_le_coe_iff.mp hle) (fun z => hcoc t.1 0 0 0 0 z)
  have hmass := intervalMass_le_of_density_comparison γ t Q hQ b c hb
    (hi t.1 0 0 t.1 0 t.2)
    (fun z => (mul_pos (hpos 0 t.1 t.2 z 0) (Real.exp_pos _)).le) hcomparison
  have hlogb : Real.log b ≤ |Real.log b| := le_abs_self _
  have hmul : |Real.log b| ≤ |Real.log b| * t.1 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (abs_nonneg (Real.log b))
  have hfactor : b * Real.exp (-c*t.1) ≤ Real.exp (R*t.1) := by
    rw [← Real.exp_log hb, ← Real.exp_add, Real.exp_le_exp]
    dsimp [c]
    linarith only [hlogb, hmul]
  have hlog := ENNReal.log_monotone (hmass.trans (ENNReal.ofReal_le_ofReal hfactor))
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
  unfold genericDeviationLogRate
  calc
    _ ≤ ((t.1⁻¹ : ℝ) : EReal) * ((R*t.1 : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_nonneg.mpr t.2.le))
    _ = (R : EReal) := by rw [← EReal.coe_mul, inv_mul_eq_div, mul_div_cancel_right₀ _ t.2.ne']

private theorem generic_polymer_deviations_infinite_side_right
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_extension : (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      (∀ r x s y t z : ℝ,
        genericCocycle γ r x s y + genericCocycle γ s y t z =
          genericCocycle γ r x t z) ∧
      (∀ (s x r t y : ℝ) (hrt : r < t),
        Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
        Real.exp (genericCocycle γ s x t y) =
          ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
      ∀ t : ℝ, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1) ∧
    ∀ t : ℝ, Measure.map (fun γ => genericProfile γ t) ν =
      Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (h_green_marginal : ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
      Measurable G ∧
      (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
        G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
      Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
        Measure.map G M.probability)
    (h_speed_law : ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q → ∀ t x : ℝ,
        AEMeasurable (fun X => -genericSpeedLimsup X)
          (genericWholeLaw t (Q t x)).toMeasure ∧
        (∀ᵐ X ∂(genericWholeLaw t (Q t x)).toMeasure,
          ∃ v : ℝ, is_realized_generic_speed X (v : EReal) ∧
            -genericSpeedLimsup X = (-v : ℝ)) ∧
        genericSpeedPushforward t (Q t x) {⊥, ⊤} = 0 ∧
        IsProbabilityMeasure (genericSpeedLaw t (Q t x)))
    (h_speed_endpoints : ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
          lamPlus = genericSpeedEssentialSup 0 (Q 0 0) ∧
          lamMinus = genericSpeedEssentialInf 0 (Q 0 0))
    (h_unbounded_support : ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        has_unbounded_right_speed_support 0 (Q 0 0) →
          ∀ mu : ℝ, 0 < mu →
            Tendsto (genericSeparatedIncrementInf γ mu) genericSpatialScalingFilter (𝓝 ⊤)) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
          lamPlus = ⊤ → ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu = ⊥ := by
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨⟨E0, hE0, hE0full, hExt⟩, _⟩ := h_extension
  obtain ⟨G, hG, hGval, hGlaw⟩ := h_green_marginal
  obtain ⟨E1, hE1, hE1full, hLaw⟩ := h_speed_law
  obtain ⟨E2, hE2, hE2full, hEnds⟩ := h_speed_endpoints
  obtain ⟨E3, hE3, hE3full, hDiverges⟩ := h_unbounded_support
  have conull (E : Set AppendixCExtension.Gamma) (hE : MeasurableSet E) (hfull : ν E = 1) :
      ∀ᵐ γ ∂ν, γ ∈ E := by
    change E ∈ ae ν
    rw [mem_ae_iff, measure_compl hE (measure_ne_top ν E), measure_univ, hfull, tsub_self]
  have hgood : ∀ᵐ γ ∂ν, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
      ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
        lamPlus = ⊤ → ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu = ⊥ := by
    filter_upwards [conull E0 hE0 hE0full, conull E1 hE1 hE1full,
      conull E2 hE2 hE2full, conull E3 hE3 hE3full, greenShapeAtOrigin_ae M ν G hG hGval hGlaw]
      with γ hγ0 hγ1 hγ2 hγ3 hγshape
    intro Q hQ lamMinus lamPlus hslopes htop b hb
    obtain ⟨K, hK⟩ := hγshape
    obtain ⟨hpos, hcoc, hi, _⟩ := hExt γ hγ0
    -- The extended upper endpoint gives positive tails in the finite speed law.
    have hsup := (hEnds γ hγ2 Q hQ lamMinus lamPlus hslopes).1.symm.trans htop
    have hfinite := (hLaw γ hγ1 Q hQ 0 0).2.2.1
    have hsupport := unboundedRightSpeedSupport_of_essSup_top (Q 0 0) hsup hfinite
    -- Lemma `lm:bb559` gives the denominator comparison for the same family.
    exact genericDeviationLimsup_eq_bot_of_separation γ K hK Q hQ b hb hpos hcoc
      (fun s x r t y hrt => (hi s x r t y hrt).1) (hDiverges γ hγ3 Q hQ hsupport b hb)
  obtain ⟨E, hEae, hE, hsub⟩ := hgood.exists_measurable_mem
  exact ⟨E, hE, (mem_ae_iff_prob_eq_one hE).mp hEae, hsub⟩

set_option linter.unusedVariables false in
/-- Both bounds in `Qb-LDP3`, conditional on `stationary_extension_properties_provider`
(KM-PROVE-MAIN-EXTENSION), `stationary_extension_green_marginal` (KM-PROVE-MAIN-GREEN-MARGINAL),
`generic_speed_law_properties_provider` (KM-PROVE-MAIN-SPEED-LAW),
`generic_speed_essential_endpoints_provider` (KM-PROVE-MAIN-SPEED-ENDPOINTS), and
`generic_spatial_increment_diverges_of_unbounded_speed_support_provider`
(KM-PROVE-MAIN-UNBOUNDED-SUPPORT). -/
theorem generic_polymer_deviations_infinite_side_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν)
    (h_extension : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
        (∀ r x s y t z : ℝ,
          genericCocycle γ r x s y + genericCocycle γ s y t z =
            genericCocycle γ r x t z) ∧
        (∀ (s x r t y : ℝ) (hrt : r < t),
          Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
          Real.exp (genericCocycle γ s x t y) =
            ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
        ∀ t : ℝ, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1) ∧
      ∀ t : ℝ, Measure.map (fun γ => genericProfile γ t) ν =
        Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (h_green_marginal : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ G : Ω → C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ),
        Measurable G ∧
        (∀ (ω : Ω) (q : GreensCDRP.strictTimeOrderedQuadruples),
          G ω q = AppendixC.green (M.green ω) q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∧
        Measure.map (fun γ : AppendixCExtension.Gamma => γ.1) ν =
          Measure.map G M.probability)
    (h_speed_law : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q → ∀ t x : ℝ,
          AEMeasurable (fun X => -genericSpeedLimsup X)
            (genericWholeLaw t (Q t x)).toMeasure ∧
          (∀ᵐ X ∂(genericWholeLaw t (Q t x)).toMeasure,
            ∃ v : ℝ, is_realized_generic_speed X (v : EReal) ∧
              -genericSpeedLimsup X = (-v : ℝ)) ∧
          genericSpeedPushforward t (Q t x) {⊥, ⊤} = 0 ∧
          IsProbabilityMeasure (genericSpeedLaw t (Q t x)))
    (h_speed_endpoints : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
            lamPlus = genericSpeedEssentialSup 0 (Q 0 0) ∧
            lamMinus = genericSpeedEssentialInf 0 (Q 0 0))
    (h_unbounded_support : ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          has_unbounded_right_speed_support 0 (Q 0 0) →
            ∀ mu : ℝ, 0 < mu →
              Tendsto (genericSeparatedIncrementInf γ mu) genericSpatialScalingFilter (𝓝 ⊤)) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →

          ((lamPlus = ⊤ → ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu = ⊥) ∧
            (lamMinus = ⊥ → ∀ mu : ℝ, mu < 0 →
              genericDeviationLimsup Q mu 0 = ⊥)) := by
  let : IsProbabilityMeasure ν := hν.1
  have hright := generic_polymer_deviations_infinite_side_right M P ν hν
    (h_extension M P hP ν hν) (h_green_marginal M P ν hν)
    (h_speed_law M P hP ν hν) (h_speed_endpoints M P hP ν hν)
    (h_unbounded_support M P hP ν hν)
  obtain ⟨E, hE, hEfull, hEright⟩ := hright
  -- Reflect the stationary data and their common extension before applying the right bound.
  let νr := ν.map genericDeviationReflectGamma
  obtain ⟨Mr, Pr, hPr, hPrerg, hνr, hslopes⟩ :=
    exists_genericDeviation_reflectedExtension M P hP ν hν
  let : IsProbabilityMeasure Pr := hPr
  obtain ⟨Er, hEr, hErfull, hErright⟩ := generic_polymer_deviations_infinite_side_right
    Mr Pr νr hνr (h_extension Mr Pr hPrerg νr hνr) (h_green_marginal Mr Pr νr hνr)
    (h_speed_law Mr Pr hPrerg νr hνr) (h_speed_endpoints Mr Pr hPrerg νr hνr)
    (h_unbounded_support Mr Pr hPrerg νr hνr)
  -- Intersect the two full-measure events on the input law.
  let A := genericDeviationReflectGamma ⁻¹' Er
  have hA : MeasurableSet A := genericDeviationReflectGamma_measurable hEr
  have hAfull : ν A = 1 :=
    (Measure.map_apply genericDeviationReflectGamma_measurable hEr).symm.trans hErfull
  have hAc : ν Aᶜ = 0 := (prob_compl_eq_zero_iff hA).mpr hAfull
  refine ⟨E ∩ A, hE.inter hA, (measure_inter_conull hAc).trans hEfull, ?_⟩
  intro γ hγ Q hQ lamMinus lamPlus hsl
  refine ⟨hEright γ hγ.1 Q hQ lamMinus lamPlus hsl, ?_⟩
  intro hbot mu hmu
  -- Push the input family forward by path negation, then read back the same mass.
  obtain ⟨Qr, hQr, hmass⟩ := genericDeviation_reflectedFamily γ Q hQ
  have htop : -lamMinus = ⊤ := by rw [hbot, EReal.neg_bot]
  have hlim := hErright (genericDeviationReflectGamma γ) hγ.2 Qr hQr
    (-lamPlus) (-lamMinus) (hslopes lamMinus lamPlus hsl) htop (-mu) (neg_pos.mpr hmu)
  rwa [hmass, neg_neg] at hlim

end KPZErgodicity

end
