module

public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import PathLaws.Frozen.KS.GreenSymmetries.Is_physical_height_with_drift
public import PathLaws.Frozen.KS.GreenSymmetries.HeightInShearedFrame
public import PathLaws.Frozen.KS.GreenSymmetries.HeightWithShearCorrection
public import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenShearIdentDistrib
public import KPZErgodicity.Main.Busemann.BrownianRestartProofsAux
public import KPZErgodicity.AppendixC.FieldCarriers
public import GreensCDRP.Topology.CICM.Coordinates

@[expose] public section

namespace PathLaws.KS

open GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory

private theorem law_congr {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} {f g f' g' : Ω → A} (h : IdentDistrib f g P P)
    (hf : f' =ᵐ[P] f) (hg : g' =ᵐ[P] g) : IdentDistrib f' g' P P :=
  ((IdentDistrib.of_ae_eq h.aemeasurable_fst hf.symm).symm.trans h).trans
    (IdentDistrib.of_ae_eq h.aemeasurable_snd hg.symm)

local instance : LocallyCompactSpace ↥(Set.Ici (0 : ℝ)) :=
  isClosed_Ici.locallyCompactSpace

local notation "FutureGreen" => C(BrownianFutureGreenDomain 0, ℝ)

local instance : LocallyCompactSpace (BrownianFutureGreenDomain 0) :=
  (show IsClosed {p : ↥strictTimeOrderedQuadruples | 0 ≤ p.1.1} from
    isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace

/-- Restrict the shear law eq:Z_shear to future start times and combine it with
indepFun_futureGreen_of_futureNoise for the independent initial profile in KS-E11. -/
private theorem joint_future_shear_identDistrib
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ)
    (F : Ω → α) (hF : AEMeasurable F P)
    (hF_indep : IndepFun F (KPZInvariance.futureNoise W 0) P) :
    IdentDistrib
      (fun ω => (F ω, (shearedGreen (Z ω) 0 (-θ)).comp ⟨Subtype.val, continuous_subtype_val⟩))
      (fun ω => (F ω, brownianFutureGreen (Z ω) 0)) P P := by
  let restrictFuture (g : ContinuousGreen) : FutureGreen :=
    g.comp ⟨Subtype.val, continuous_subtype_val⟩
  change IdentDistrib (fun ω => (F ω, restrictFuture (shearedGreen (Z ω) 0 (-θ)))) _ P P
  -- Restriction of the whole-field shear law supplies the future Green marginal.
  have hr : Measurable restrictFuture := ContinuousMap.measurable_iff_eval.mpr fun p =>
    ContinuousMap.measurable_eval p.1
  have hmarg : IdentDistrib (fun ω => restrictFuture (shearedGreen (Z ω) 0 (-θ)))
      (fun ω => brownianFutureGreen (Z ω) 0) P P :=
    (continuousGreen_shear_identDistrib P W hW Z hZ 0 (-θ)).comp hr
  have hind := indepFun_futureGreen_of_futureNoise P W Z hZ 0 F hF_indep
  -- Shearing changes the space coordinates only, so it acts on the future restriction.
  let q : C(BrownianFutureGreenDomain 0, BrownianFutureGreenDomain 0) :=
    ⟨fun p => ⟨⟨(p.1.1.1, p.1.1.2.1 + (-θ) * (p.1.1.1 - 0),
      p.1.1.2.2.1, p.1.1.2.2.2 + (-θ) * (p.1.1.2.2.1 - 0)), p.1.2⟩, p.2⟩,
      by fun_prop⟩
  let weight : C(BrownianFutureGreenDomain 0, ℝ) :=
    ⟨fun p => Real.exp ((-θ) * (p.1.1.2.2.2 - p.1.1.2.1) +
      (-θ) ^ 2 * (p.1.1.2.2.1 - p.1.1.1) / 2), by fun_prop⟩
  let shear : FutureGreen → FutureGreen := fun g => weight * g.comp q
  have hshear : Measurable shear := ContinuousMap.measurable_iff_eval.mpr fun p =>
    (ContinuousMap.measurable_eval (q p)).const_mul (weight p)
  have hind_shear : IndepFun F (fun ω => restrictFuture (shearedGreen (Z ω) 0 (-θ))) P :=
    hind.comp measurable_id hshear
  -- Both independent pairs have the same product of marginal laws.
  refine ⟨hF.prodMk hmarg.aemeasurable_fst, hF.prodMk hmarg.aemeasurable_snd, ?_⟩
  rw [hind_shear.map_prod_eq_prod_map_map hF hmarg.aemeasurable_fst,
    hind.map_prod_eq_prod_map_map hF hmarg.aemeasurable_snd, hmarg.map_eq]

/-- At positive times the convolution in rmk:shear cancels the spatial tilt
in the integrand and yields the correction in eq:h_shear. -/
private theorem sheared_convolution (z : NormalizedGreenFunction) (f : HeightProfile)
    (θ t x : ℝ) (ht : 0 < t) (h : HeightPath)
    (hsol : is_physical_height_with_drift z f θ h) :
    let integrand := fun y => shearedGreen z 0 (-θ) ⟨(0, y, t, x), ht⟩ * Real.exp (f.1 y)
    Integrable integrand ∧ 0 < (∫ y, integrand y) ∧
      heightInShearedFrame θ h (⟨t, ht.le⟩, x) =
        Real.log (∫ y, integrand y) + θ * x - θ ^ 2 / 2 * t := by
  let c := θ * x - θ ^ 2 / 2 * t
  let tilted := fun y => physicalGreen z t (x - θ * t) 0 y ht * Real.exp (f.1 y + θ * y)
  obtain ⟨hint, hpos, hvalue⟩ := hsol.2 t ht (x - θ * t)
  change Integrable tilted at hint
  change 0 < (∫ y, tilted y) at hpos
  -- At start time zero, the shear leaves the starting position unchanged.
  have hcancel :
      (fun y => shearedGreen z 0 (-θ) ⟨(0, y, t, x), ht⟩ * Real.exp (f.1 y)) =
        fun y => Real.exp (-c) * tilted y := by
    funext y
    change Real.exp ((-θ) * (x - y) + (-θ) ^ 2 * (t - 0) / 2) *
      greenFunction z 1 0 (y + (-θ) * ((0 : ℝ) - 0)) t (x + (-θ) * (t - 0)) ht *
      Real.exp (f.1 y) = Real.exp (-c) * tilted y
    simp only [sub_zero, mul_zero, add_zero, neg_mul, ← sub_eq_add_neg, tilted]
    rw [show -(θ * (x - y)) + (-θ) ^ 2 * t / 2 = -c + θ * y by dsimp [c]; ring,
      Real.exp_add, Real.exp_add]
    ring
  -- A positive constant factor preserves integrability and strict positivity.
  simp only [hcancel, integral_const_mul]
  refine ⟨hint.const_mul _, mul_pos (Real.exp_pos _) hpos, ?_⟩
  change h (⟨t, ht.le⟩, x - θ * t) = _
  change h (⟨t, ht.le⟩, x - θ * t) = Real.log (∫ y, tilted y) at hvalue
  rw [hvalue, Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp]
  dsimp [c]
  ring

/-- The whole height-path law in Dunlap–Sørensen, rmk:shear and eq:h_shear,
with the KS-E11 correction for independent random initial data. The sealed chaos
shear covariance gives the whole Green law through
continuousGreen_shear_identDistrib_provider. Restriction and future-noise
independence give the joint law with the initial profile. The convolution
identity and the common initial values give the finite height laws. -/
theorem height_shear_identDistrib_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ)
    (F : Ω → KPZErgodicity.HeightProfile) (hF : AEMeasurable F P)
    (hF_indep : IndepFun F (KPZInvariance.futureNoise W 0) P)
    (hθ h₀ : Ω → HeightPath)
    (hsol : ∀ᵐ ω ∂P, is_physical_height_with_drift (Z ω) (F ω) θ (hθ ω) ∧
      is_physical_height_with_drift (Z ω) (F ω) 0 (h₀ ω)) :
    IdentDistrib (fun ω => heightInShearedFrame θ (hθ ω))
      (fun ω => heightWithShearCorrection θ (h₀ ω)) P P := by
  classical
  let shearedFuture (ω : Ω) : FutureGreen :=
    (shearedGreen (Z ω) 0 (-θ)).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hjoint : IdentDistrib (fun ω => (F ω, shearedFuture ω))
      (fun ω => (F ω, brownianFutureGreen (Z ω) 0)) P P :=
    joint_future_shear_identDistrib P W hW Z hZ θ F hF hF_indep
  -- Evaluation of the exponentiated profile is continuous jointly with position.
  have hprofile : Continuous (fun f : HeightProfile =>
      (⟨(expCKPZ f).1, (expCKPZ f).2.1⟩ : C(ℝ, ℝ))) :=
    (continuous_iff_le_induced.mpr cicmTopology_le_induced_val).comp continuous_expCKPZ
  have hexp : Measurable (fun p : HeightProfile × ℝ => Real.exp (p.1.1 p.2)) :=
    continuous_eval.measurable.comp ((hprofile.measurable.comp measurable_fst).prodMk measurable_snd)
  have hreadout (p : Set.Ici (0 : ℝ) × ℝ) :
      ∃ readout : HeightProfile × FutureGreen → ℝ ⊕ Unit, Measurable readout ∧
        (fun ω => Sum.inl (heightInShearedFrame θ (hθ ω) p)) =ᵐ[P]
          (fun ω => readout (F ω, shearedFuture ω)) ∧
        (fun ω => Sum.inl (heightWithShearCorrection θ (h₀ ω) p)) =ᵐ[P]
          (fun ω => readout (F ω, brownianFutureGreen (Z ω) 0)) := by
    rcases p with ⟨⟨t, ht⟩, x⟩
    rcases eq_or_lt_of_le ht with rfl | ht
    · -- At time zero both paths read the common initial value with the tilt.
      refine ⟨fun a => Sum.inl (a.1.1 x + θ * x), ?_, ?_, ?_⟩
      · have he := hexp.comp
          (measurable_fst.prodMk measurable_const :
            Measurable (fun a : HeightProfile × FutureGreen => (a.1, x)))
        exact measurable_inl.comp
          (by simpa only [Function.comp_apply, Real.log_exp] using he.log.add_const (θ * x))
      · filter_upwards [hsol] with ω hω
        apply congrArg Sum.inl
        change hθ ω (⟨0, le_rfl⟩, x - θ * 0) = _
        rw [mul_zero, sub_zero, hω.1.1 x]
      · filter_upwards [hsol] with ω hω
        apply congrArg Sum.inl
        change h₀ ω (⟨0, le_rfl⟩, x) + θ * x - θ ^ 2 / 2 * 0 = _
        rw [hω.2.1 x, zero_mul, add_zero, mul_zero, sub_zero]
    · -- At positive times a readout exists on the locus of positive integrable convolutions.
      let q : ℝ → BrownianFutureGreenDomain 0 := fun y => ⟨⟨(0, y, t, x), ht⟩, le_rfl⟩
      let kernel (a : HeightProfile × FutureGreen) (y : ℝ) := a.2 (q y) * Real.exp (a.1.1 y)
      have hq : Continuous q := by
        dsimp only [q]
        fun_prop
      have hk : Measurable (Function.uncurry kernel) :=
        (continuous_eval.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
          (hq.measurable.comp measurable_snd))).mul
          (hexp.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have hint : Measurable (fun a => ∫ y, kernel a y) :=
        hk.stronglyMeasurable.integral_prod_right.measurable
      refine ⟨fun a => if Integrable (kernel a) ∧ 0 < (∫ y, kernel a y) then
        Sum.inl (Real.log (∫ y, kernel a y) + θ * x - θ ^ 2 / 2 * t)
        else Sum.inr (), ?_, ?_, ?_⟩
      · exact Measurable.ite
          ((_root_.measurableSet_integrable hk.stronglyMeasurable).inter
            (measurableSet_lt measurable_const hint))
          (measurable_inl.comp ((hint.log.add_const _).sub_const _)) measurable_const
      · filter_upwards [hsol] with ω hω
        obtain ⟨hi, hp, hv⟩ := sheared_convolution (Z ω) (F ω) θ t x ht (hθ ω) hω.1
        have hguard : Integrable (kernel (F ω, shearedFuture ω)) volume ∧
            0 < (∫ y, kernel (F ω, shearedFuture ω) y) := ⟨hi, hp⟩
        rw [ite_eq_left hguard]
        exact congrArg Sum.inl hv
      · filter_upwards [hsol] with ω hω
        obtain ⟨hi, hp, hv⟩ := hω.2.2 t ht x
        simp only [zero_mul, add_zero] at hi hp hv
        have hguard : Integrable (kernel (F ω, brownianFutureGreen (Z ω) 0)) volume ∧
            0 < (∫ y, kernel (F ω, brownianFutureGreen (Z ω) 0) y) := ⟨hi, hp⟩
        rw [ite_eq_left hguard]
        apply congrArg Sum.inl
        exact congrArg (fun v => v + θ * x - θ ^ 2 / 2 * t) hv
  -- Apply the same readouts on both sides, simultaneously at any finite family.
  choose readout hmeas hleft hright using hreadout
  have hfinite (n : ℕ) (p : Fin n → Set.Ici (0 : ℝ) × ℝ) :
      IdentDistrib (fun ω i => heightInShearedFrame θ (hθ ω) (p i))
        (fun ω i => heightWithShearCorrection θ (h₀ ω) (p i)) P P := by
    have hlaw := hjoint.comp (Measurable.of_eval fun i => hmeas (p i))
    have hvalues := law_congr hlaw
      (ae_all_iff.mpr (fun i => hleft (p i)) |>.mono fun _ hω => funext hω)
      (ae_all_iff.mpr (fun i => hright (p i)) |>.mono fun _ hω => funext hω)
    -- On both sides every tagged coordinate is a real height value.
    exact hvalues.comp (Measurable.of_eval fun i =>
      (measurable_id.sumElim (measurable_const (a := (0 : ℝ)))).comp (measurable_pi_apply i))
  -- The finite laws give coordinate measurability and determine the continuous path law.
  refine PathLaws.identDistrib_continuous_of_fin_eval ?_ ?_ hfinite
  · exact PathLaws.aemeasurable_continuousMap_of_eval fun p =>
      (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable
        (hfinite 1 (fun _ => p)).aemeasurable_fst
  · exact PathLaws.aemeasurable_continuousMap_of_eval fun p =>
      (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable
        (hfinite 1 (fun _ => p)).aemeasurable_snd

end PathLaws.KS

end
