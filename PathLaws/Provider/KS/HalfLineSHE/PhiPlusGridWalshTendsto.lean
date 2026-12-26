module

public import PathLaws.Provider.KS.HalfLineSHE.PhiPlusGridWalshTendstoAux
public import PathLaws.Frozen.KS.HalfLineSHE.KilledWalshIntegrand
import PathLaws.Frozen.KS.HalfLineSHE.GPlusGridTendsto
import PathLaws.Frozen.KS.HalfLineGrid.GPlusGridLeHeat
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.WalshChaos.HeatKernelTransforms
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal PathLaws.KS

private theorem gridKernel_tendsto_dyadic (t x s y : ℝ) (hst : s < t)
    (hGrid : ∀ n, IntegrableOn (gridHeatWeight (dyadicMesh n) s ⟨t, hst⟩ y x)
      (positiveOrthant _)) :
    Tendsto (fun n => GPlusGrid (dyadicMesh n) t x s y hst (hGrid n)) atTop
      (𝓝 (GPlus t x s y hst)) := by
  obtain ⟨_, hkernel⟩ := GPlusGrid_tendsto t x s y hst
  have hm : Tendsto dyadicMesh atTop (Filter.comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝[>] 0)) := by
    refine tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (dyadicMesh n).2⟩)
    change Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0)
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num))
  exact hkernel.comp hm

private theorem precutGrid_nonneg_antitone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → NormalizedGreenFunction} {θ : ℝ}
    {E : Set Ω} {Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t}
    {hD : ∀ (t : Ioi (0 : ℝ)) x (ω : E), Integrable (tiltedPartitionWeight (Z ω) θ t x t.2)}
    {hDpos : ∀ (t : Ioi (0 : ℝ)) x (ω : E), 0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω)}
    {hQ : ∀ (t : Ioi (0 : ℝ)) x (ω : E), IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω)
      (hDpos t x ω) (Q t x ω)}
    {Φ : ℕ → Ioi (0 : ℝ) → ℝ → Ω → ℝ}
    (hΦ : ∀ n, IsPrecutGridField P W Z (dyadicMesh n) θ Q hD hDpos hQ (Φ n))
    (s : Ioi (0 : ℝ)) (y : ℝ) (ω : E) :
    (∀ n, 0 ≤ Φ n s y ω) ∧ Antitone (fun n => Φ n s y ω) := by
  have hnest : Antitone (fun n => positivePrecutGridSurvival (dyadicMesh n) s) := by
    apply antitone_nat_of_succ_le
    intro n Y hY r hr hmesh
    obtain ⟨k, hk⟩ := hmesh
    apply hY r hr
    refine ⟨2 * k, ?_⟩
    rw [hk]
    simp only [dyadicMesh, Subtype.coe_mk, pow_succ, Int.cast_mul, Int.cast_ofNat]
    field_simp
  have hvalue (n : ℕ) := (hΦ n).2.2 s y ω
  refine ⟨fun n => ?_, fun i j hij => ?_⟩
  · rw [hvalue]
    unfold phiPrecutGrid
    exact mul_nonneg measureReal_nonneg (hDpos s y ω).le
  · change Φ j s y ω ≤ Φ i s y ω
    simp only [hvalue, phiPrecutGrid]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (hnest hij)) (hDpos s y ω).le

private theorem heat_sq_exp_integrable (t : Ioi (0 : ℝ)) (x θ : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ => heat (t - q.1) (x - q.2) ^ 2 * Real.exp (2 * θ * q.2))
      (Ioo 0 (t : ℝ) ×ˢ (univ : Set ℝ)) := by
  let f (q : ℝ × ℝ) := heat (t - q.1) (x - q.2) ^ 2 * Real.exp (2 * θ * q.2)
  have hm : Measurable f := (measurable_heat.comp (f := fun q : ℝ × ℝ => (t - q.1, x - q.2))
    (by fun_prop)).pow_const 2 |>.mul (by fun_prop)
  have hnonneg : ∀ q, 0 ≤ f q := fun q => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg)).2 ?_⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  let b (s : ℝ) := (t - s) ^ (-(1 / 2 : ℝ))
  let A := Real.exp (2 * θ * x + θ ^ 2 * t) * (Real.sqrt (2 * Real.pi))⁻¹
  have hA : 0 ≤ A := by positivity
  have hb : IntegrableOn b (Ioo 0 (t : ℝ)) := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (t : ℝ))
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left t
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.le).1
      (by simpa only [sub_self, sub_zero] using hi.symm)
  -- Complete the square in the exponential and integrate the resulting heat kernel.
  have hspace (s : ℝ) (hs : s ∈ Ioo 0 (t : ℝ)) :
      (∫⁻ y : ℝ, ENNReal.ofReal (f (s, y))) ≤ ENNReal.ofReal (A * b s) := by
    let u := (t : ℝ) - s
    let m := x + θ * u
    have hu : 0 < u := sub_pos.mpr hs.2
    have htilt (y : ℝ) : f (s, y) = Real.exp (2 * θ * x + θ ^ 2 * u) * heat u (m - y) ^ 2 := by
      change heat u (x - y) ^ 2 * Real.exp (2 * θ * y) = _
      rw [show m - y = (x - y) + θ * u by dsimp [m]; ring, heat_shear, mul_pow]
      have hexp (z : ℝ) : Real.exp z ^ 2 = Real.exp (z + z) := by rw [pow_two, Real.exp_add]
      rw [hexp, ← mul_assoc, ← Real.exp_add, show
        2 * θ * x + θ ^ 2 * u + ((-θ * (x - y) - θ ^ 2 * u / 2) +
          (-θ * (x - y) - θ ^ 2 * u / 2)) = 2 * θ * y by ring, mul_comm]
    have hpdf (y : ℝ) : heat u (m - y) = gaussianPDFReal m ⟨u, hu.le⟩ y := by
      rw [heat_sub_comm, heat_eq_centered_gaussianPDFReal hu, gaussianPDFReal_sub, zero_add]
      rfl
    have hheat (y : ℝ) : heat u (m - y) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * b s := by
      have he : (Real.sqrt (2 * Real.pi * u))⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ * b s := by
        rw [Real.sqrt_mul (by positivity), mul_inv_rev, mul_comm]
        dsimp [b, u]
        rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
      rw [HeatKernel.heat_eq_of_pos hu, he]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hpoint (y : ℝ) : f (s, y) ≤ (A * b s) * heat u (m - y) := by
      rw [htilt, pow_two (heat u (m - y)), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (HeatKernel.heat_nonneg _ _)
      rw [show A * b s = Real.exp (2 * θ * x + θ ^ 2 * t) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * b s) by simp only [A, mul_assoc]]
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hheat y) (HeatKernel.heat_nonneg _ _) (Real.exp_nonneg _)
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1.le) (sq_nonneg θ)) _
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (A * b s) * ENNReal.ofReal (gaussianPDFReal m ⟨u, hu.le⟩ y) := by
        refine lintegral_mono fun y => ?_
        rw [← hpdf, ← ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg hu.le _))]
        exact ENNReal.ofReal_le_ofReal (hpoint y)
      _ = ENNReal.ofReal (A * b s) * ∫⁻ y, ENNReal.ofReal (gaussianPDFReal m ⟨u, hu.le⟩ y) :=
        lintegral_const_mul _ (measurable_gaussianPDFReal m ⟨u, hu.le⟩).ennreal_ofReal
      _ = _ := by
        rw [lintegral_gaussianPDFReal_eq_one _ (ne_of_gt (show (0 : ℝ≥0) < ⟨u, hu.le⟩ from hu)), mul_one]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hb.const_mul A).lintegral_lt_top
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  exact hspace s hs

private theorem secondMoment_le_of_fourth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (a C : ℝ) (ha : 0 < a) (hI : Integrable (fun ω => |f ω| ^ 4) P)
    (hfourth : (∫ ω, |f ω| ^ 4 ∂P) ≤ C * a ^ 2) :
    Integrable (fun ω => f ω ^ 2) P ∧ (∫ ω, f ω ^ 2 ∂P) ≤ (1 + C) * a := by
  let b (ω : Ω) := a + a⁻¹ * |f ω| ^ 4
  have hb : Integrable b P := (integrable_const a).add (hI.const_mul a⁻¹)
  have hdom (ω : Ω) : f ω ^ 2 ≤ b ω := by
    change f ω ^ 2 ≤ a + a⁻¹ * |f ω| ^ 4
    rw [sq_abs (f ω) |>.symm, show |f ω| ^ (4 : ℕ) = (|f ω| ^ 2) ^ 2 by ring,
      ← div_eq_inv_mul, ← sub_le_iff_le_add']
    apply (le_div_iff₀ ha).2
    nlinarith only [sq_nonneg (|f ω| ^ 2 - a), mul_nonneg (sq_nonneg |f ω|) ha.le]
  have hsq := hb.mono' (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom ω)
  refine ⟨hsq, (integral_mono hsq hb hdom).trans ?_⟩
  change (∫ ω, a + a⁻¹ * |f ω| ^ 4 ∂P) ≤ _
  rw [integral_add (integrable_const a) (hI.const_mul a⁻¹), integral_const_mul]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  calc
    _ ≤ a + a⁻¹ * (C * a ^ 2) := add_le_add_right
      (mul_le_mul_of_nonneg_left hfourth (inv_nonneg.mpr ha.le)) _
    _ = _ := by field_simp

/-- The grid and killed stochastic terms satisfy the identity in S, `eq:secondmomentintegrals`, and converge in
probability as in `eq:stochtermconverges`, lines 1833–1851 (KS-E41–E43).

Proof outline. Use a common Walsh operator for `eq:phiepsmild`. Linearity, the squared L² isometry and Fubini give
the second-moment identity. At almost every spacetime point, monotonicity and the fourth moments give uniform
integrability, so the kernel and partition limits imply convergence of the inner expectations. The integrable
free heat-square bound gives spacetime dominated convergence. Closedness supplies the limiting Walsh term,
and the isometry gives convergence in probability. -/
theorem phiPlusGrid_walsh_tendsto_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    ∃ U : halfLineDomain σ₊ → Ω → ℝ,
      IsHalfLinePolymerPartition P Z σ₊ θ U ∧ IsHalfLineField P W σ₊ U ∧
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
    ∃ Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t,
      (∀ t x, Measurable (Q t x)) ∧
    ∃ hD : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
      Integrable (tiltedPartitionWeight (Z ω) θ t x t.2),
    ∃ hDpos : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
      0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω),
    ∃ hQ : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
      IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω) (hDpos t x ω) (Q t x ω),
    ∃ Φ : ℕ → Ioi (0 : ℝ) → ℝ → Ω → ℝ,
      (∀ n, IsPrecutGridField P W Z (dyadicMesh n) θ Q hD hDpos hQ (Φ n)) ∧
    ∃ hGrid : ∀ (n : ℕ) (t x s y : ℝ) (hst : s < t),
      IntegrableOn (gridHeatWeight (dyadicMesh n) s ⟨t, hst⟩ y x) (positiveOrthant _),
    ∃ J : {J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P //
        IsWalshIntegral P W 0 (noiseFiltration P W 0) J},
      ∀ p : halfLineInterior σ₊,
        let t : Ioi (0 : ℝ) := ⟨p.1.1.1, p.2.1⟩
        let x : Ioi (0 : ℝ) := ⟨p.1.1.2, by simpa only [mem_Ioi, one_mul] using p.2.2⟩
        let F := fun n => gridWalshIntegrand (dyadicMesh n) (Φ n) t x (hGrid n t x)
        let H := killedWalshIntegrand σ₊ U p
        ∃ X : ∀ n, WalshTerm P W (F n), ∃ Y : WalshTerm P W H,
          (∀ n, IsGridMildIdentity P (dyadicMesh n) θ (Φ n) t x (hGrid n t x) J (X n)) ∧
          (∀ n,
            let f := fun ω => |walshTerm J (X n) ω - walshTerm J Y ω| ^ 2
            let g := fun (q : ℝ × ℝ) ω => |F n (ω, q) - H (ω, q)| ^ 2
            let μ := volume.restrict (Ioo 0 (t : ℝ) ×ˢ (univ : Set ℝ))
            Integrable f P ∧ (∀ᵐ q ∂μ, Integrable (g q) P) ∧
              Integrable (fun q => ∫ ω, g q ω ∂P) μ ∧
              (∫ ω, f ω ∂P) = ∫ q, (∫ ω, g q ω ∂P) ∂μ) ∧
          TendstoInMeasure P (fun n => walshTerm J (X n)) atTop (walshTerm J Y) := by
  classical
  obtain ⟨E, hEm, hEa, Q, hQm, hD, hDpos, hQ, Φ, hΦ, hGrid, J, hMild⟩ :=
    exists_common_dyadic_grid_mild P W hW Z hZ θ
  obtain ⟨U, hU, hUf, hUlim⟩ := exists_halfLinePartition_of_dyadic_grid P W hW Z hZ θ hEa hΦ
  refine ⟨U, hU, hUf, E, hEm, hEa, Q, hQm, hD, hDpos, hQ, Φ, hΦ, hGrid, J, ?_⟩
  intro p
  let t : Ioi (0 : ℝ) := ⟨p.1.1.1, p.2.1⟩
  let x : Ioi (0 : ℝ) := ⟨p.1.1.2, by simpa only [mem_Ioi, one_mul] using p.2.2⟩
  let F n := gridWalshIntegrand (dyadicMesh n) (Φ n) t x (hGrid n t x)
  let H := killedWalshIntegrand σ₊ U p
  change ∃ X : ∀ n, WalshTerm P W (F n), _
  choose X hX using fun n => hMild n t x
  let S := Ioo 0 (t : ℝ) ×ˢ (univ : Set ℝ)
  let A : Set (Ω × (ℝ × ℝ)) := {q | q.2.1 ∈ Ioo 0 (t : ℝ)}
  let I : Set (Ω × (ℝ × ℝ)) := {q | q.2.1 ∈ Ioo 0 (t : ℝ) ∧ 0 < q.2.2}
  have hA : MeasurableSet A := measurableSet_Ioo.preimage measurable_snd.fst
  have hI : MeasurableSet I := hA.inter (measurableSet_Ioi.preimage measurable_snd.snd)
  let inside (q : ℝ × ℝ) (hq : q.1 ∈ Ioo 0 (t : ℝ) ∧ 0 < q.2) : halfLineInterior σ₊ :=
    ⟨⟨q, hq.1.1.le, by simpa only [one_mul] using hq.2.le,
        fun e => hq.1.1.ne' (congrArg Prod.fst e)⟩,
      hq.1.1, by simpa only [one_mul] using hq.2⟩
  let value n (q : Ω × (ℝ × ℝ)) :=
    if hq : q ∈ I then Φ n ⟨q.2.1, hq.1.1⟩ q.2.2 q.1 else 0
  let limitValue (q : Ω × (ℝ × ℝ)) :=
    if hq : q ∈ I then U (inside q.2 hq).1 q.1 else 0
  -- Transfer the sectionwise partition limits to the product measure.
  have hvalueM (n : ℕ) : Measurable (value n) := by
    refine Measurable.dite (f := fun q : I => Φ n ⟨q.1.2.1, q.2.1.1⟩ q.1.2.2 q.1.1)
      (g := fun _ => 0) ((hΦ n).1.comp (f := fun q : I => (q.1.1, ((⟨q.1.2.1, q.2.1.1⟩ : Ioi (0 : ℝ)), q.1.2.2))) ?_)
      measurable_const hI
    exact (measurable_fst.comp measurable_subtype_coe).prodMk
      ((measurable_snd.fst.comp measurable_subtype_coe).subtype_mk.prodMk
        (measurable_snd.snd.comp measurable_subtype_coe))
  have hlimitM : Measurable limitValue := by
    refine Measurable.dite (f := fun q : I => U (inside q.1.2 q.2).1 q.1.1) (g := fun _ => 0)
      (hUf.1.comp (f := fun q : I => (q.1.1, (inside q.1.2 q.2).1)) ?_) measurable_const hI
    exact (measurable_fst.comp measurable_subtype_coe).prodMk
      ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
  have hvlim : ∀ᵐ q ∂P.prod (volume : Measure (ℝ × ℝ)),
      Tendsto (fun n => value n q) atTop (𝓝 (limitValue q)) := by
    have hmeas := measurableSet_tendsto_fun hvalueM hlimitM (l := atTop)
    refine (Measure.ae_prod_iff_ae_ae hmeas).2 ((Measure.ae_ae_comm hmeas).2 ?_)
    apply ae_of_all
    intro q
    by_cases hq : q.1 ∈ Ioo 0 (t : ℝ) ∧ 0 < q.2
    · let r := inside q hq
      filter_upwards [hUlim r] with ω hω
      simpa only [value, limitValue, dite_eq_left (show (ω, q) ∈ I from hq)] using hω
    · exact ae_of_all _ fun ω => by simp only [value, limitValue,
        dite_eq_right (show (ω, q) ∉ I from hq), tendsto_const_nhds]
  have hEaProd : ∀ᵐ q ∂P.prod (volume : Measure (ℝ × ℝ)), q.1 ∈ E :=
    Measure.quasiMeasurePreserving_fst.ae hEa
  have hsupport (n : ℕ) (q : Ω × (ℝ × ℝ)) (hq : q.2.1 ∉ Ioo 0 (t : ℝ)) :
      F n q = 0 ∧ H q = 0 := by
    have hnot : ¬ (q.2.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ₊.1 * q.2.2) := fun h => hq h.1
    exact ⟨dite_eq_right hq, dite_eq_right hnot⟩
  -- Use the dyadic kernel limit; outside the positive half-line the killed
  -- kernel vanishes and the precut fields are bounded by their first term.
  have hlim : ∀ᵐ q ∂P.prod volume, Tendsto (fun n => F n q) atTop (𝓝 (H q)) := by
    filter_upwards [hvlim, hEaProd] with q hq hω
    by_cases hs : q ∈ A
    · let s : Ioi (0 : ℝ) := ⟨q.2.1, hs.1⟩
      let y := q.2.2
      let k n := GPlusGrid (dyadicMesh n) t x s y hs.2 (hGrid n t x s y hs.2)
      have hk := gridKernel_tendsto_dyadic t x s y hs.2 (fun n => hGrid n t x s y hs.2)
      have hFeq (n : ℕ) : F n q = k n * Φ n s y q.1 := by
        exact dite_eq_left (show q.2.1 ∈ Ioo 0 (t : ℝ) from hs)
      by_cases hy : 0 < y
      · have hi : q ∈ I := ⟨hs, hy⟩
        have hlimΦ : Tendsto (fun n => Φ n s y q.1) atTop (𝓝 (U (inside q.2 hi).1 q.1)) := by
          simpa only [value, limitValue, dite_eq_left hi] using hq
        have hH : H q = GPlus t x s y hs.2 * U (inside q.2 hi).1 q.1 := by
          have hpos : 0 < σ₊.1 * q.2.2 := by simpa only [one_mul] using hy
          unfold H killedWalshIntegrand
          rw [dite_eq_left (show q.2.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ₊.1 * q.2.2 from ⟨hs, hpos⟩)]
          simp only [one_mul]
          rfl
        rw [hH]
        simpa only [hFeq] using hk.mul hlimΦ
      · have hzero : GPlus t x s y hs.2 = 0 := by
          have hy' : y.toNNReal = 0 := Real.toNNReal_eq_zero.mpr (le_of_not_gt hy)
          simp only [GPlus, PathLaws.killedHalfLineDensity, hy', NNReal.coe_zero, sub_zero, add_zero,
            sub_self]
          exact congrFun (Set.indicator_zero' _) _
        have hH : H q = 0 := by
          exact dite_eq_right (show ¬ (q.2.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ₊.1 * q.2.2) from
            fun h => hy (by simpa only [one_mul] using h.2))
        have ⟨hnonneg, hanti⟩ := precutGrid_nonneg_antitone hΦ s y ⟨q.1, hω⟩
        have hk0 (n : ℕ) : 0 ≤ k n := by
          obtain ⟨_, hk0, _⟩ := GPlusGrid_le_heat (dyadicMesh n) t x s y hs.2
          exact hk0
        rw [hH]
        rw [hzero] at hk
        refine squeeze_zero (g := fun n => k n * Φ 0 s y q.1) (fun n => by rw [hFeq]; exact mul_nonneg (hk0 n) (hnonneg n))
          (fun n => by rw [hFeq]; exact mul_le_mul_of_nonneg_left (hanti (Nat.zero_le n)) (hk0 n))
          (by simpa only [zero_mul] using hk.mul_const (Φ 0 s y q.1))
    · have hzero := fun n => hsupport n q hs
      simp only [(hzero 0).2, funext (fun n => (hzero n).1), tendsto_const_nhds]
  let B (q : Ω × (ℝ × ℝ)) :=
    if hs : q ∈ A then
      4 * heat (t - q.2.1) (x - q.2.2) ^ 2 * (Φ 0 ⟨q.2.1, hs.1⟩ q.2.2 q.1) ^ 2
    else 0
  -- The fourth moment bounds the second moment of the first grid field.
  obtain ⟨C, hC⟩ := precutGrid_fourthMoment_le P W hW Z hZ θ hEa hΦ t
  have hsecond (s : Ioi (0 : ℝ)) (y : ℝ) (hs : (s : ℝ) ≤ t) :
      Integrable (fun ω => Φ 0 s y ω ^ 2) P ∧
        (∫ ω, Φ 0 s y ω ^ 2 ∂P) ≤ (1 + C) * Real.exp (2 * θ * y) := by
    have hf : Measurable (Φ 0 s y) :=
      (hΦ 0).1.comp (f := fun ω => (ω, (s, y))) (by fun_prop)
    refine secondMoment_le_of_fourth hf _ C (Real.exp_pos _) (hC s y hs 0).1 ?_
    rw [← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (2 * θ * y) = 4 * θ * y by push_cast; ring]
    exact (hC s y hs 0).2
  have hBm : Measurable B := by
    have hh := measurable_heat.comp (f := fun q : A => ((t : ℝ) - q.1.2.1, (x : ℝ) - q.1.2.2))
      (by fun_prop)
    have hΦm := (hΦ 0).1.comp
      (f := fun q : A => (q.1.1, (⟨q.1.2.1, q.2.1⟩, q.1.2.2)))
      ((measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.fst.comp measurable_subtype_coe).subtype_mk.prodMk
          (measurable_snd.snd.comp measurable_subtype_coe)))
    exact Measurable.dite (f := fun q : A =>
      4 * heat (t - q.1.2.1) (x - q.1.2.2) ^ 2 *
        (Φ 0 ⟨q.1.2.1, q.2.1⟩ q.1.2.2 q.1.1) ^ 2) (g := fun _ => 0)
      ((measurable_const.mul (hh.pow_const 2)).mul (hΦm.pow_const 2)) measurable_const hA
  have hBnonneg (q : Ω × (ℝ × ℝ)) : 0 ≤ B q := by
    unfold B
    split <;> positivity
  have hBi : Integrable B (P.prod volume) := by
    refine (integrable_prod_iff' hBm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · apply ae_of_all
      intro q
      by_cases hs : q.1 ∈ Ioo 0 (t : ℝ)
      · have heq : (fun ω => B (ω, q)) = fun ω => 4 * heat (t - q.1) (x - q.2) ^ 2 *
            (Φ 0 ⟨q.1, hs.1⟩ q.2 ω) ^ 2 :=
          funext fun ω => dite_eq_left (show (ω, q) ∈ A from hs)
        rw [heq]
        exact (hsecond ⟨q.1, hs.1⟩ q.2 hs.2.le).1.const_mul _
      · have heq : (fun ω => B (ω, q)) = fun _ => 0 :=
          funext fun ω => dite_eq_right (show (ω, q) ∉ A from hs)
        rw [heq]
        exact integrable_zero _ _ _
    · let b := S.indicator (fun q => (4 * (1 + C)) *
        (heat (t - q.1) (x - q.2) ^ 2 * Real.exp (2 * θ * q.2)))
      have hb : Integrable b := (integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)).2
        ((heat_sq_exp_integrable t x θ).const_mul _)
      refine hb.mono' (hBm.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable ?_
      apply ae_of_all
      intro q
      have hn : 0 ≤ ∫ ω, ‖B (ω, q)‖ ∂P := integral_nonneg fun ω => norm_nonneg _
      rw [Real.norm_of_nonneg hn]
      simp only [Real.norm_of_nonneg (hBnonneg _)]
      by_cases hs : q.1 ∈ Ioo 0 (t : ℝ)
      · have heq : (fun ω => B (ω, q)) = fun ω => 4 * heat (t - q.1) (x - q.2) ^ 2 *
            (Φ 0 ⟨q.1, hs.1⟩ q.2 ω) ^ 2 :=
          funext fun ω => dite_eq_left (show (ω, q) ∈ A from hs)
        dsimp only [b]
        rw [heq, integral_const_mul, indicator_of_mem (show q ∈ S from ⟨hs, mem_univ _⟩)]
        calc
          _ ≤ (4 * heat (t - q.1) (x - q.2) ^ 2) *
              ((1 + C) * Real.exp (2 * θ * q.2)) :=
            mul_le_mul_of_nonneg_left (hsecond ⟨q.1, hs.1⟩ q.2 hs.2.le).2 (by positivity)
          _ = _ := by ring
      · have heq : (fun ω => B (ω, q)) = fun _ => 0 :=
          funext fun ω => dite_eq_right (show (ω, q) ∉ A from hs)
        dsimp only [b]
        rw [heq, indicator_of_notMem (show q ∉ S from fun h => hs h.1), integral_zero]
  -- Both terms inherit the same heat-kernel majorant, including the limit
  -- by closure of the pointwise inequalities.
  have hBbound (n : ℕ) : ∀ᵐ q ∂P.prod volume, |F n q - H q| ^ 2 ≤ B q := by
    filter_upwards [hEaProd, hlim] with q hω hq
    by_cases hs : q ∈ A
    · let s : Ioi (0 : ℝ) := ⟨q.2.1, hs.1⟩
      let y := q.2.2
      let b := heat (t - s) (x - y) * Φ 0 s y q.1
      have ⟨hnonneg, hanti⟩ := precutGrid_nonneg_antitone hΦ s y ⟨q.1, hω⟩
      have hFbound (m : ℕ) : 0 ≤ F m q ∧ F m q ≤ b := by
        obtain ⟨_, hk0, hk⟩ := GPlusGrid_le_heat (dyadicMesh m) t x s y hs.2
        change 0 ≤ GPlusGrid (dyadicMesh m) t x s y hs.2 (hGrid m t x s y hs.2) at hk0
        change GPlusGrid (dyadicMesh m) t x s y hs.2 (hGrid m t x s y hs.2) ≤
          heat (t - s) (x - y) at hk
        change 0 ≤ gridWalshIntegrand _ _ _ _ _ q ∧ gridWalshIntegrand _ _ _ _ _ q ≤ b
        rw [gridWalshIntegrand, dite_eq_left (show q.2.1 ∈ Ioo 0 (t : ℝ) from hs)]
        exact ⟨mul_nonneg hk0 (hnonneg m),
          mul_le_mul hk (hanti (Nat.zero_le m)) (hnonneg m) (HeatKernel.heat_nonneg _ _)⟩
      have hH0 := ge_of_tendsto' hq (fun m => (hFbound m).1)
      have hHb := le_of_tendsto' hq (fun m => (hFbound m).2)
      have habs : |F n q - H q| ≤ 2 * b := abs_le.2
        ⟨by linarith only [(hFbound n).1, (hFbound n).2, hHb],
         by linarith only [(hFbound n).2, hH0, hHb]⟩
      calc
        _ ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs _
        _ = B q := by
          dsimp only [B, b, s, y]
          rw [dite_eq_left hs]
          ring
    · have hz := hsupport n q hs
      simp only [B, dite_eq_right hs, hz.1, hz.2, sub_self, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), le_refl]
  obtain ⟨Y, hIto, hstoch⟩ := walshTerm_tendsto_of_dominated P J t F H B X hBi hBbound hlim hsupport
  exact ⟨X, Y, fun n => hX n, hIto, hstoch⟩

end PathLaws.KS

end
