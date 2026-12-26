module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.Spaces.X
import PathLaws.Provider.KS.GeometryEvolution.HeightDifferenceOrderedIntegralsAux
import PathLaws.Frozen.KS.GeometryEvolution.OrderedSourcePlane
import PathLaws.Frozen.KS.GeometryEvolution.ZProduct
import PathLaws.Frozen.KS.GeometryEvolution.K
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
import PathLaws.Provider.KS.PhysicalEvolution.PhysicalEvolutionExistsUniqueAe
import GreensCDRP.KMG.Provider.StrictTotalPositivity
import GreensCDRP.KPZ.Provider.SlopeConservation
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace PathLaws.KS.GeometryEvolution

open Filter GreensCDRP MeasureTheory
open scoped ENNReal Topology

private theorem isOpen_orderedSourcePlane : IsOpen orderedSourcePlane :=
  isOpen_lt continuous_fst continuous_snd

-- The two-point specialization of the cited strict total positivity theorem.
private theorem zProduct_swap_lt {z : NormalizedGreenFunction}
    (hz : HasStrictlyTotallyPositiveGreenFunction z)
    {s t : ℝ} (hst : s < t) {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    {y : ℝ × ℝ} (hy : y ∈ orderedSourcePlane) :
    zProduct z s t hst x₁ x₂ y.swap < zProduct z s t hst x₁ x₂ y := by
  let x : Fin 2 → ℝ := ![x₁, x₂]
  let w : Fin 2 → ℝ := ![y.1, y.2]
  have hx' : x ∈ weylChamber 2 := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact hx
  have hw : w ∈ weylChamber 2 := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact hy
  have hdet := hz 2 (by decide) s t hst 1 x w hx' hw
  change 0 < (Matrix.of fun i j => physicalGreen z t (x j) s (w i) hst).det at hdet
  rw [Matrix.det_fin_two] at hdet
  apply sub_pos.mp
  change 0 < physicalGreen z t x₁ s y.1 hst * physicalGreen z t x₂ s y.2 hst -
    physicalGreen z t x₁ s y.2 hst * physicalGreen z t x₂ s y.1 hst
  rw [mul_comm (physicalGreen z t x₁ s y.2 hst)]
  exact hdet

-- The factored difference in prop:Xpreserved is positive throughout the ordered plane.
private theorem physical_height_difference_strictMono
    (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution z H) (hz : HasStrictlyTotallyPositiveGreenFunction z)
    (s t : ℝ) (hst : s < t) (p : ↥ckpz × ↥ckpz)
    (hp : StrictMono (fun x => p.2.1 x - p.1.1 x)) :
    StrictMono (fun x =>
      (H (p.2, ⟨(s, t), hst.le⟩)).1 x - (H (p.1, ⟨(s, t), hst.le⟩)).1 x) := by
  intro x₁ x₂ hx
  let z₁₂ := zProduct z s t hst x₁ x₂
  let N : ℝ × ℝ → ℝ := fun y => z₁₂ y * k p y + z₁₂ y.swap * k p y.swap
  let D : ℝ × ℝ → ℝ := fun y => z₁₂ y.swap * k p y + z₁₂ y * k p y.swap
  obtain ⟨hN, hD, -, hpD, hlog⟩ := height_difference_ordered_ratio z H hH s t hst p x₁ x₂
  have hpoint (y : ℝ × ℝ) (hy : y ∈ orderedSourcePlane) : 0 < N y - D y := by
    have hzlt := zProduct_swap_lt hz hst hx hy
    have hklt : k p y.swap < k p y := by
      apply Real.exp_lt_exp.mpr
      have hp' := hp (show y.1 < y.2 from hy)
      change p.1.1 y.2 + p.2.1 y.1 < p.1.1 y.1 + p.2.1 y.2
      linarith only [hp']
    have hfactor : N y - D y = (z₁₂ y - z₁₂ y.swap) * (k p y - k p y.swap) := by
      dsimp only [N, D]
      ring
    rw [hfactor]
    exact mul_pos (sub_pos.mpr hzlt) (sub_pos.mpr hklt)
  -- The open ordered plane has positive volume, so strict positivity survives integration.
  have hA := isOpen_orderedSourcePlane.measurableSet
  have hsign : 0 ≤ᵐ[volume.restrict orderedSourcePlane] fun y => N y - D y :=
    (ae_restrict_mem hA).mono fun y hy => (hpoint y hy).le
  have hpos : 0 < ∫ y in orderedSourcePlane, N y - D y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hsign (hN.sub hD)).2
    have hsub : orderedSourcePlane ⊆ Function.support (fun y => N y - D y) ∩
        orderedSourcePlane := fun y hy => ⟨(hpoint y hy).ne', hy⟩
    have hnonempty : orderedSourcePlane.Nonempty := ⟨(0, 1), show (0 : ℝ) < 1 from zero_lt_one⟩
    exact (isOpen_orderedSourcePlane.measure_pos volume hnonempty).trans_le
      (measure_mono hsub)
  rw [integral_sub hN hD] at hpos
  -- The denominator is positive and the ratio exceeds one.
  apply sub_pos.mp
  rw [hlog]
  exact Real.log_pos ((one_lt_div hpD).2 (sub_pos.mp hpos))

private theorem ckpz_mem_asymptoticSlopeClass (f : ↥ckpz) (a : ℝ)
    (hbot : Tendsto (fun x => f.1 x / x) atBot (𝓝 a))
    (htop : Tendsto (fun x => f.1 x / x) atTop (𝓝 a)) :
    f.1 ∈ asymptoticSlopeClass a a := by
  -- Continuity gives measurability and bounds on each compact interval.
  refine ⟨f.2.1.measurable, fun R => ?_, hbot, htop⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (K := Set.Icc (-R) R) f.2.1.abs.continuousOn
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

-- Identify the cited slope theorem's density readout with the real convolution.
private theorem physical_height_eq_density_readout
    (z : NormalizedGreenFunction) (H : PhysicalHeightEvolution)
    (hH : is_physical_evolution z H) (hz : HasStrictlyTotallyPositiveGreenFunction z)
    (f : ↥ckpz) (s t : ℝ) (hst : s < t) :
    (H (f, ⟨(s, t), hst.le⟩)).1 = fun x =>
      Real.log (superposition z 1 s t x hst
        (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y))))).toReal := by
  funext x
  obtain ⟨hi, -, hlog⟩ := hH.2.1 f s t hst x
  have hgreen (y : ℝ) : 0 < physicalGreen z t x s y hst := by
    have hc (a : ℝ) : (fun _ : Fin 1 => a) ∈ weylChamber 1 := by
      exact fun i j hij => (hij.ne (Subsingleton.elim i j)).elim
    have hdet := hz 1 (by decide) s t hst 1 (fun _ => x) (fun _ => y) (hc x) (hc y)
    change 0 < (Matrix.of fun _ _ : Fin 1 => physicalGreen z t x s y hst).det at hdet
    rwa [Matrix.det_fin_one] at hdet
  have hexp : Measurable (fun y => Real.exp (f.1 y)) :=
    Real.continuous_exp.measurable.comp f.2.1.measurable
  have hker : AEMeasurable (fun y => physicalGreen z t x s y hst) volume := by
    have heq : (fun y => physicalGreen z t x s y hst * Real.exp (f.1 y) /
        Real.exp (f.1 y)) = fun y => physicalGreen z t x s y hst := by
      funext y
      exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'
    rw [← heq]
    exact hi.aemeasurable.div hexp.aemeasurable
  rw [hlog, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y => (mul_pos (hgreen y) (Real.exp_pos _)).le) hi.aestronglyMeasurable]
  congr 2
  change (∫⁻ y, ENNReal.ofReal (physicalGreen z t x s y hst * Real.exp (f.1 y))) =
    ∫⁻ y, ENNReal.ofReal (physicalGreen z t x s y hst)
      ∂(volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y))))
  rw [lintegral_withDensity_eq_lintegral_mul₀ hexp.aemeasurable.ennreal_ofReal
    hker.ennreal_ofReal]
  apply lintegral_congr
  intro y
  rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Dunlap–Sørensen, Proposition 2.3 (prop:Xpreserved): physical KPZ evolution
preserves the two slopes and strict ordering on a common full-probability event. -/
theorem X_preserved_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (θ : Set.Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂P, ∃ hz : HasUniquePhysicalEvolution (Z ω),
      ∀ (s : ℝ) (p : ↥ckpz × ↥ckpz), p ∈ X θ → ∀ (t : ℝ) (hst : s < t),
        let H := physicalEvolution (Z ω) hz
        (H (p.1, ⟨(s, t), hst.le⟩), H (p.2, ⟨(s, t), hst.le⟩)) ∈ X θ := by
  -- Intersect the events before choosing the profiles and times.
  filter_upwards [physical_evolution_existsUnique_ae_provider P W hW Z hZ,
    GreensCDRP.Provider.kpz_height_preserves_asymptotic_slopes_ae Ω P W hW Z hZ,
    GreensCDRP.Provider.greenFunction_strict_total_positivity_ae Ω P W hW Z hZ]
    with ω hz hslopes htp
  refine ⟨hz, fun s p hp t hst => ?_⟩
  let H := physicalEvolution (Z ω) hz
  have hH : is_physical_evolution (Z ω) H :=
    (physicalEvolution_characterization_of_unique_provider (Z ω) hz).1
  obtain ⟨⟨hmTop, hmBot, hpTop, hpBot⟩, hmono⟩ := hp
  -- Transfer both endpoint slopes from the Green height readout.
  have htransfer (f : ↥ckpz) (a : ℝ) (hf : f.1 ∈ asymptoticSlopeClass a a) :
      (H (f, ⟨(s, t), hst.le⟩)).1 ∈ asymptoticSlopeClass a a := by
    rw [physical_height_eq_density_readout (Z ω) H hH htp f s t hst]
    exact (hslopes a a 1 f.1 hf s t hst).2.1
  have hm := htransfer p.1 (-θ.1) (ckpz_mem_asymptoticSlopeClass p.1 _ hmBot hmTop)
  have hp := htransfer p.2 θ.1 (ckpz_mem_asymptoticSlopeClass p.2 _ hpBot hpTop)
  -- Strict total positivity and strict input ordering give the increase of the height difference.
  exact ⟨⟨hm.2.2.2, hm.2.2.1, hp.2.2.2, hp.2.2.1⟩,
    physical_height_difference_strictMono (Z ω) H hH htp s t hst p hmono⟩

end PathLaws.KS.GeometryEvolution

end
