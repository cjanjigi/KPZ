module

public import PathLaws.Provider.KS.HalfLineGrid.PhiPlusGridMildAux
public import PathLaws.Frozen.KS.HalfLineGrid.GridInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.GridWalshIntegrand
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.MildSolutions.RestartDatum
import GreensCDRP.MeasureTheory.FiniteWeightedFubini
import GreensCDRP.Walsh.Defs
import GreensCDRP.WalshChaos.HeatKernelTransforms
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PathLaws.Frozen.KS.HalfLineGrid.GPlusGridComp

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Endpoint measurability of the kernel in `eq:Gepsdef` at fixed times. -/
theorem measurable_gridHeat_endpoints (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s)
    (h : ∀ y x, IntegrableOn (gridHeatWeight ε s t y x) (positiveOrthant _)) :
    Measurable (fun p : ℝ × ℝ => GPlusGrid ε t p.2 s p.1 t.2 (h p.1 p.2)) := by
  let n := (interiorMeshIndices ε s t).card
  let τ := gridTimes ε s t
  have hq : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => pinnedCoordinates p.1.1 p.1.2 p.2) :=
    (continuous_fst.fst.finCons (continuous_snd.finSnoc (A := fun _ => ℝ)
      continuous_fst.snd)).measurable
  have hw : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ) => gridHeatWeight ε s t p.1.1 p.1.2 p.2) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have hm := ((measurable_pi_apply i.succ).comp hq).sub ((measurable_pi_apply i.castSucc).comp hq)
    exact measurable_heat.comp (measurable_const.prodMk hm)
  exact (hw.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Fin n → ℝ)).restrict (positiveOrthant n))).measurable

/-- The deterministic convolution across a mesh cut in the proof of `eq:phiepsmild`. -/
theorem gridInitialIntegrand_comp_atCut (ε : Ioi (0 : ℝ)) (θ x : ℝ)
    (t : Ioi (0 : ℝ)) (k : ℤ) (hc : 0 < (k : ℝ) * ε) (hct : (k : ℝ) * ε < t)
    (hGrid : ∀ (t x s y : ℝ) (hst : s < t),
      IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _))
    (hheat : IntegrableOn (fun z => Real.exp (θ * z) * heat (t : ℝ) (x - z)) (Ioi 0)) :
    let c := (k : ℝ) * ε
    let A := fun y => GPlusGrid ε t x c y hct (hGrid t x c y hct)
    let j := fun y => ∫ z in Ioi 0, gridInitialIntegrand ε θ c y hc (fun z => hGrid c y 0 z hc) z
    let j' := gridInitialIntegrand ε θ t x t.2 (fun z => hGrid t x 0 z t.2)
    IntegrableOn j' (Ioi 0) ∧ IntegrableOn (fun y => A y * j y) (Ioi 0) ∧
      (∫ y in Ioi 0, A y * j y) = ∫ z in Ioi 0, j' z := by
  intro c A j j'
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let B y z := GPlusGrid ε c y 0 z hc (hGrid c y 0 z hc)
  have hA : Measurable A :=
    (measurable_gridHeat_endpoints ε c ⟨t, hct⟩ (fun y z => hGrid t z c y hct)).comp
      (f := fun y : ℝ => (y, x)) (measurable_id.prodMk measurable_const)
  have hB : Measurable (fun p : ℝ × ℝ => B p.2 p.1) :=
    measurable_gridHeat_endpoints ε 0 ⟨c, hc⟩ (fun z y => hGrid c y 0 z hc)
  have hJ : Measurable j' :=
    ((measurable_gridHeat_endpoints ε 0 t (fun y z => hGrid t z 0 y t.2)).comp
      (f := fun y : ℝ => (y, x)) (measurable_id.prodMk measurable_const)).mul
      (((measurable_const (a := θ)).mul measurable_id).exp)
  have h0 t x s y hst :
      0 ≤ GPlusGrid ε t x s y hst (hGrid t x s y hst) ∧
      GPlusGrid ε t x s y hst (hGrid t x s y hst) ≤ heat (t - s) (x - y) :=
    (Classical.choose_spec (gridHeatWeight_integrableOn_and_bounds ε t x s y hst))
  have hint : Integrable j' μ := hheat.mono' hJ.aestronglyMeasurable (ae_of_all _ fun z => by
    change ‖GPlusGrid ε t x 0 z t.2 (hGrid t x 0 z t.2) * Real.exp (θ * z)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (h0 t x 0 z t.2).1 (Real.exp_pos _).le), mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using (h0 t x 0 z t.2).2) (Real.exp_pos _).le)
  let H (p : ℝ × ℝ) := A p.2 * B p.2 p.1 * Real.exp (θ * p.1)
  have hH : Measurable H :=
    ((hA.comp measurable_snd).mul hB).mul ((measurable_const.mul measurable_fst).exp)
  -- Compose in the cut coordinate first, with the original starting point fixed.
  have hslice (z : ℝ) : Integrable (fun y => H (z, y)) μ ∧ (∫ y, H (z, y) ∂μ) = j' z := by
    obtain ⟨_, _, _, hb, he⟩ := GPlusGrid_comp ε t x 0 z k hc hct
    have hb' : Integrable (fun y => A y * B y z) μ := hb
    refine ⟨hb'.mul_const (Real.exp (θ * z)), ?_⟩
    change (∫ y, A y * B y z * Real.exp (θ * z) ∂μ) = _
    rw [integral_mul_const]
    exact congrArg (· * Real.exp (θ * z)) he
  have hHH : Integrable H (μ.prod μ) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).2 ⟨ae_of_all _ fun z => (hslice z).1, ?_⟩
    apply hint.congr
    refine ae_of_all _ fun z => (hslice z).2.symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg (h0 t x c y hct).1 (h0 c y 0 z hc).1)
      (Real.exp_pos _).le) |>.symm
  have he (y : ℝ) : (∫ z, H (z, y) ∂μ) = A y * j y := by
    change (∫ z, A y * B y z * Real.exp (θ * z) ∂μ) = A y * j y
    simp_rw [mul_assoc]
    exact integral_const_mul (A y) _
  refine ⟨hint, hHH.integral_prod_right.congr (ae_of_all _ he), ?_⟩
  calc
    _ = ∫ y, ∫ z, H (z, y) ∂μ ∂μ := by simp_rw [he]; rfl
    _ = ∫ z, ∫ y, H (z, y) ∂μ ∂μ := (integral_integral_swap hHH).symm
    _ = _ := by simp_rw [fun z => (hslice z).2]; rfl

/-- Joint kernel measurability for the stochastic Fubini step of `eq:phiepsmild`. -/
theorem measurable_GPlusGrid_at_terminal (ε : Ioi (0 : ℝ)) (t : ℝ)
    (h : ∀ (s : Iio t) y x, IntegrableOn (gridHeatWeight ε s ⟨t, s.2⟩ y x) (positiveOrthant _)) :
    Measurable (fun p : Iio t × ℝ × ℝ => GPlusGrid ε t p.2.2 p.1 p.2.1 p.1.2 (h p.1 p.2.1 p.2.2)) := by
  classical
  let A := Iio t × ℝ × ℝ
  let mesh (p : A) := interiorMeshIndices ε p.1 ⟨t, p.1.2⟩
  let f (p : A) := GPlusGrid ε t p.2.2 p.1 p.2.1 p.1.2 (h p.1 p.2.1 p.2.2)
  let fiber (M : Finset ℤ) : Set A := {p | mesh p = M}
  have hmesh : Measurable mesh := by
    exact (measurable_of_countable (fun k : ℤ => Finset.Ioo k ⌈t / (ε : ℝ)⌉)).comp
      ((measurable_subtype_coe.comp measurable_fst).div_const (ε : ℝ)).floor
  have hf (M : Finset ℤ) : Measurable (fun p : fiber M => f p) := by
    let τ (p : fiber M) :=
      pinnedCoordinates (p.1.1 : ℝ) t (fun i => (M.orderEmbOfFin rfl i : ℤ) * (ε : ℝ))
    let q (p : fiber M × (Fin M.card → ℝ)) := pinnedCoordinates p.1.1.2.1 p.1.1.2.2 p.2
    have hs : Measurable (fun p : fiber M => (p.1.1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
    have hτ (i : Fin (M.card + 2)) : Measurable (fun p => τ p i) := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [τ, pinnedCoordinates_last]
        exact measurable_const
      · refine Fin.cases ?_ (fun k => ?_) j
        · simpa only [Fin.castSucc_zero, τ, pinnedCoordinates_zero] using hs
        · simp only [τ, pinnedCoordinates_interior]
          exact measurable_const
    have hq : Measurable q := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [q, pinnedCoordinates_last]
        exact
          (measurable_snd.snd.comp (measurable_subtype_coe.comp measurable_fst) :
            Measurable (fun p : fiber M × (Fin M.card → ℝ) => p.1.1.2.2))
      · refine Fin.cases ?_ (fun k => ?_) j
        · simp only [q, Fin.castSucc_zero, pinnedCoordinates_zero]
          exact
            (measurable_snd.fst.comp (measurable_subtype_coe.comp measurable_fst) :
              Measurable (fun p : fiber M × (Fin M.card → ℝ) => p.1.1.2.1))
        · simp only [q, pinnedCoordinates_interior]
          exact (measurable_pi_apply k).comp
            (measurable_snd : Measurable (Prod.snd : fiber M × (Fin M.card → ℝ) → _))
    let F (p : fiber M × (Fin M.card → ℝ)) := ∏ i : Fin (M.card + 1),
      heat (τ p.1 i.succ - τ p.1 i.castSucc) (q p i.succ - q p i.castSucc)
    have hF : Measurable F := by
      refine Finset.measurable_prod _ fun i _ => measurable_heat.comp (f := fun p : fiber M × (Fin M.card → ℝ) =>
        (τ p.1 i.succ - τ p.1 i.castSucc, q p i.succ - q p i.castSucc)) ?_
      exact (((hτ i.succ).sub (hτ i.castSucc)).comp measurable_fst).prodMk
        (((measurable_pi_apply i.succ).comp hq).sub ((measurable_pi_apply i.castSucc).comp hq))
    have he (s : Iio t) (x y : ℝ) (M' : Finset ℤ)
        (heq : M' = interiorMeshIndices ε s ⟨t, s.2⟩) :
        (∫ w in positiveOrthant M'.card, ∏ i : Fin (M'.card + 1),
          let τ := pinnedCoordinates (s : ℝ) t (fun i => (M'.orderEmbOfFin rfl i : ℤ) * (ε : ℝ))
          let q := pinnedCoordinates y x w
          heat (τ i.succ - τ i.castSucc) (q i.succ - q i.castSucc)) =
            GPlusGrid ε t x s y s.2 (h s y x) := by
      subst M'
      rfl
    have hF' := (hF.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Fin M.card → ℝ)).restrict (positiveOrthant _))).measurable
    have heq : (fun p : fiber M => ∫ w in positiveOrthant _, F (p, w)) = fun p : fiber M => f p :=
      funext fun p => he p.1.1 p.1.2.2 p.1.2.1 M p.2.symm
    rw [← heq]
    exact hF'
  have hcover : ⋃ M, fiber M = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨mesh p, rfl⟩
  have hagree (i j : Finset ℤ) (p : A) (hi : p ∈ fiber i) (hj : p ∈ fiber j) :
      f (⟨p, hi⟩ : fiber i) = f (⟨p, hj⟩ : fiber j) := rfl
  have heq : liftCover fiber (fun _ p => f p) hagree hcover = f := funext fun p =>
    liftCover_of_mem (i := mesh p) (show p ∈ fiber (mesh p) from rfl)
  change Measurable f
  rw [← heq]
  exact measurable_liftCover fiber (fun M => hmesh (measurableSet_singleton M))
    (fun M p => f p) hf hagree hcover

private theorem lintegral_heat_sub (u x : ℝ) (hu : 0 < u) :
    (∫⁻ z, ENNReal.ofReal (heat u (x - z))) = 1 := by
  simpa only [heat_sub_comm u x] using lintegral_heat_datum hu x

private theorem lintegral_sqHeat_exp (u y θ : ℝ) (hu : 0 < u) :
    (∫⁻ z, ENNReal.ofReal (heat u (y - z) ^ 2 * Real.exp (2 * θ * z))) ≤
      ENNReal.ofReal (Real.exp (2 * θ * y + θ ^ 2 * u)) *
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * u))⁻¹) := by
  let m := y + θ * u
  let A := Real.exp (2 * θ * y + θ ^ 2 * u)
  let B := (Real.sqrt (2 * Real.pi * u))⁻¹
  have hm (z : ℝ) : heat u (y - z) ^ 2 * Real.exp (2 * θ * z) = A * heat u (m - z) ^ 2 := by
    rw [show m - z = (y - z) + θ * u by dsimp [m]; ring, heat_shear, mul_pow]
    have he (a : ℝ) : Real.exp a ^ 2 = Real.exp (a + a) := by rw [pow_two, Real.exp_add]
    rw [he, ← mul_assoc, ← Real.exp_add]
    rw [show 2 * θ * y + θ ^ 2 * u +
      ((-θ * (y - z) - θ ^ 2 * u / 2) + (-θ * (y - z) - θ ^ 2 * u / 2)) = 2 * θ * z by ring]
    exact mul_comm _ _
  have hb (z : ℝ) : heat u (m - z) ≤ B := by
    rw [HeatKernel.heat_eq_of_pos hu]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  calc
    _ ≤ ∫⁻ z, (ENNReal.ofReal A * ENNReal.ofReal B) * ENNReal.ofReal (heat u (m - z)) := by
      refine lintegral_mono fun z => ?_
      rw [hm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul
        (mul_nonneg (Real.exp_pos _).le (by positivity))]
      exact ENNReal.ofReal_le_ofReal (by
        rw [mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb z) (HeatKernel.heat_nonneg _ _))
          (Real.exp_pos _).le)
    _ = _ := by
      rw [lintegral_const_mul _ (by exact (measurable_heat.comp (measurable_const.prodMk
        (measurable_const.sub measurable_id))).ennreal_ofReal), lintegral_heat_sub u m hu, mul_one]

/-- The weighted square of the free heat kernel in KS-E43 has an integrable time singularity. -/
theorem sqHeat_exp_spacetime_bound (c θ : ℝ) (hc : 0 < c) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : ℝ,
      (∫⁻ s in Ioo 0 c, ∫⁻ z, ENNReal.ofReal
        (heat (c - s) (y - z) ^ 2 * Real.exp (2 * θ * z))) ≤
        ENNReal.ofReal (Real.exp (2 * θ * y)) * C := by
  let b (s : ℝ) := (c - s) ^ (-(1 / 2 : ℝ))
  have hb : IntegrableOn b (Ioo 0 c) := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c)
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left c
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).1 (by simpa only [sub_self, sub_zero] using hi.symm)
  let A := ENNReal.ofReal (Real.exp (θ ^ 2 * c)) * ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹)
  let C := A * ∫⁻ s in Ioo 0 c, ENNReal.ofReal (b s)
  refine ⟨C, ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    hb.lintegral_lt_top, fun y => ?_⟩
  calc
    _ ≤ ∫⁻ s in Ioo 0 c, (ENNReal.ofReal (Real.exp (2 * θ * y)) * A) * ENNReal.ofReal (b s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      have hu := sub_pos.2 hs.2
      have he : (Real.sqrt (2 * Real.pi * (c - s)))⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ * b s := by
        rw [Real.sqrt_mul (by positivity), mul_inv_rev, mul_comm]
        dsimp [b]
        rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
      refine (lintegral_sqHeat_exp (c - s) y θ hu).trans ?_
      rw [he, ENNReal.ofReal_mul (by positivity), Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hExp : ENNReal.ofReal (Real.exp (θ ^ 2 * (c - s))) ≤
          ENNReal.ofReal (Real.exp (θ ^ 2 * c)) := ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self c hs.1.le) (sq_nonneg θ)))
      refine (mul_le_mul' (mul_le_mul' le_rfl hExp) le_rfl).trans_eq ?_
      unfold A
      ac_rfl
    _ = _ := by
      rw [lintegral_const_mul'' _ hb.1.aemeasurable.ennreal_ofReal]
      exact mul_assoc _ _ _

/-- The exponential second-moment envelope gives the weighted Walsh norm in KS-E43. -/
theorem exists_gridWalsh_sq_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ε : Ioi (0 : ℝ)) (c : Ioi (0 : ℝ)) (θ : ℝ)
    (Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ)
    (hm : Measurable (fun p : Ω × Ioi (0 : ℝ) × ℝ => Φ p.2.1 p.2.2 p.1))
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hΦ : ∀ (s : Ioi (0 : ℝ)), (s : ℝ) < c → ∀ z,
      (∫⁻ ω, ENNReal.ofReal (Φ s z ω ^ 2) ∂P) ≤ B * ENNReal.ofReal (Real.exp (2 * θ * z)))
    (hGrid : ∀ (t x s y : ℝ) (hst : s < t),
      IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y,
      (∫⁻ p, ‖gridWalshIntegrand ε Φ c y (hGrid c y) p‖ₑ ^ 2
        ∂(P.prod (volume : Measure (ℝ × ℝ)))) ≤ C * ENNReal.ofReal (Real.exp (2 * θ * y)) := by
  classical
  obtain ⟨C, hC, htime⟩ := sqHeat_exp_spacetime_bound c θ c.2
  refine ⟨B * C, ENNReal.mul_lt_top hB hC, fun y => ?_⟩
  let S : Set (Ω × (ℝ × ℝ)) := (fun p => p.2.1) ⁻¹' Ioo 0 (c : ℝ)
  let D : Ω × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    if hs : p ∈ S then
      ENNReal.ofReal (heat ((c : ℝ) - p.2.1) (y - p.2.2) ^ 2) *
        ENNReal.ofReal (Φ ⟨p.2.1, hs.1⟩ p.2.2 p.1 ^ 2)
    else 0
  have hDm : Measurable D := by
    have harg : Measurable (fun p : S => (p.1.1, (⟨p.1.2.1, p.2.1⟩ : Ioi (0 : ℝ)), p.1.2.2)) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        (((measurable_snd.fst.comp measurable_subtype_coe).subtype_mk).prodMk
          (measurable_snd.snd.comp measurable_subtype_coe))
    have hh : Measurable (fun p : S => heat ((c : ℝ) - p.1.2.1) (y - p.1.2.2)) :=
      measurable_heat.comp (f := fun p : S => ((c : ℝ) - p.1.2.1, y - p.1.2.2))
        ((measurable_const.sub (measurable_snd.fst.comp measurable_subtype_coe)).prodMk
          (measurable_const.sub (measurable_snd.snd.comp measurable_subtype_coe)))
    exact ((hh.pow_const 2).ennreal_ofReal.mul ((hm.comp harg).pow_const 2).ennreal_ofReal).dite
      measurable_const (measurableSet_Ioo.preimage measurable_snd.fst)
  have hle (p : Ω × (ℝ × ℝ)) : ‖gridWalshIntegrand ε Φ c y (hGrid c y) p‖ₑ ^ 2 ≤ D p := by
    by_cases hs : p.2.1 ∈ Ioo 0 (c : ℝ)
    · have hb := Classical.choose_spec (gridHeatWeight_integrableOn_and_bounds ε c y p.2.1 p.2.2 hs.2)
      change 0 ≤ GPlusGrid ε c y p.2.1 p.2.2 hs.2 (hGrid c y p.2.1 p.2.2 hs.2) ∧
        GPlusGrid ε c y p.2.1 p.2.2 hs.2 (hGrid c y p.2.1 p.2.2 hs.2) ≤
          heat ((c : ℝ) - p.2.1) (y - p.2.2) at hb
      have hDp : D p = ENNReal.ofReal (heat ((c : ℝ) - p.2.1) (y - p.2.2) ^ 2) *
          ENNReal.ofReal (Φ ⟨p.2.1, hs.1⟩ p.2.2 p.1 ^ 2) := dite_eq_left (show p ∈ S from hs)
      rw [gridWalshIntegrand, dite_eq_left hs, hDp,
        enorm_mul, mul_pow, Real.enorm_of_nonneg hb.1, ← ENNReal.ofReal_pow hb.1,
        Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hb.1 hb.2 2)) le_rfl
    · have hDp : D p = 0 := dite_eq_right (show p ∉ S from hs)
      rw [gridWalshIntegrand, dite_eq_right hs, hDp]
      simp
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_prod_symm' D hDm, Measure.volume_eq_prod]
  have hdm2 : Measurable (fun q : ℝ × ℝ => ∫⁻ ω, D (ω, q) ∂P) := hDm.lintegral_prod_left'
  rw [lintegral_prod _ hdm2.aemeasurable]
  have hinner (s : ℝ) : (∫⁻ z, ∫⁻ ω, D (ω, s, z) ∂P) ≤
      (Ioo 0 (c : ℝ)).indicator (fun s => B * ∫⁻ z, ENNReal.ofReal
        (heat ((c : ℝ) - s) (y - z) ^ 2 * Real.exp (2 * θ * z))) s := by
    by_cases hs : s ∈ Ioo 0 (c : ℝ)
    · rw [indicator_of_mem hs]
      rw [← lintegral_const_mul _ (by
        exact (((measurable_heat.comp (measurable_const.prodMk
          (measurable_const.sub measurable_id))).pow_const 2).mul
          ((measurable_const.mul measurable_id).exp)).ennreal_ofReal)]
      apply lintegral_mono
      intro z
      have he (ω : Ω) : D (ω, s, z) =
          ENNReal.ofReal (heat ((c : ℝ) - s) (y - z) ^ 2) * ENNReal.ofReal (Φ ⟨s, hs.1⟩ z ω ^ 2) :=
        dite_eq_left (show (ω, s, z) ∈ S from hs)
      simp_rw [he]
      rw [lintegral_const_mul _ (by
        have hz : Measurable (fun ω => Φ ⟨s, hs.1⟩ z ω) :=
          hm.comp (f := fun ω => (ω, (⟨s, hs.1⟩ : Ioi (0 : ℝ)), z)) (measurable_id.prodMk measurable_const)
        exact (hz.pow_const 2).ennreal_ofReal), ENNReal.ofReal_mul (sq_nonneg _)]
      exact (mul_le_mul_right (hΦ ⟨s, hs.1⟩ hs.2 z) _).trans_eq (by ac_rfl)
    · rw [indicator_of_notMem hs]
      have hzero (ω : Ω) (z : ℝ) : D (ω, s, z) = 0 := dite_eq_right (show (ω, s, z) ∉ S from hs)
      simp only [hzero, lintegral_zero, le_refl]
  refine (lintegral_mono hinner).trans ?_
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by
    have hr : Measurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal (heat ((c : ℝ) - q.1) (y - q.2) ^ 2 * Real.exp (2 * θ * q.2))) :=
      (((measurable_heat.comp (f := fun q : ℝ × ℝ => ((c : ℝ) - q.1, y - q.2))
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).pow_const 2).mul
          ((measurable_const.mul measurable_snd).exp)).ennreal_ofReal
    exact hr.lintegral_prod_right')]
  exact (mul_le_mul_right (htime y) B).trans_eq (by ac_rfl)

private theorem measurable_gridWalsh_family {Ω : Type*} [MeasurableSpace Ω]
    (ε : Ioi (0 : ℝ)) (t : Ioi (0 : ℝ)) (Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ)
    (hm : Measurable (fun p : Ω × Ioi (0 : ℝ) × ℝ => Φ p.2.1 p.2.2 p.1))
    (hGrid : ∀ (t x s y : ℝ) (hst : s < t),
      IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _)) :
    Measurable (fun p : ℝ × (Ω × (ℝ × ℝ)) => gridWalshIntegrand ε Φ t p.1 (hGrid t p.1) p.2) := by
  classical
  let S : Set (ℝ × (Ω × (ℝ × ℝ))) := (fun p => p.2.2.1) ⁻¹' Ioo 0 (t : ℝ)
  have htime : Measurable (fun q : S => q.1.2.2.1) :=
    measurable_snd.snd.fst.comp measurable_subtype_coe
  have hkernel := measurable_GPlusGrid_at_terminal ε t
    (fun s y x => hGrid t x s y s.2)
  have ha : Measurable (fun q : S => ((⟨q.1.2.2.1, q.2.2⟩ : Iio (t : ℝ)), q.1.2.2.2, q.1.1)) :=
    htime.subtype_mk.prodMk ((measurable_snd.snd.snd.comp measurable_subtype_coe).prodMk
      (measurable_fst.comp measurable_subtype_coe))
  have hb : Measurable (fun q : S => (q.1.2.1, (⟨q.1.2.2.1, q.2.1⟩ : Ioi (0 : ℝ)), q.1.2.2.2)) :=
    (measurable_snd.fst.comp measurable_subtype_coe).prodMk
      (htime.subtype_mk.prodMk (measurable_snd.snd.snd.comp measurable_subtype_coe))
  have hf : Measurable (fun q : S =>
      GPlusGrid ε t q.1.1 q.1.2.2.1 q.1.2.2.2 q.2.2 (hGrid t q.1.1 q.1.2.2.1 q.1.2.2.2 q.2.2) *
        Φ ⟨q.1.2.2.1, q.2.1⟩ q.1.2.2.2 q.1.2.1) := (hkernel.comp ha).mul (hm.comp hb)
  let H (p : ℝ × (Ω × (ℝ × ℝ))) : ℝ := if hs : p ∈ S then
    GPlusGrid ε t p.1 p.2.2.1 p.2.2.2 hs.2 (hGrid t p.1 p.2.2.1 p.2.2.2 hs.2) *
      Φ ⟨p.2.2.1, hs.1⟩ p.2.2.2 p.2.1 else 0
  have hh : Measurable H := hf.dite (measurable_const (a := (0 : ℝ)))
    (measurableSet_Ioo.preimage measurable_snd.snd.fst)
  have he : (fun p : ℝ × (Ω × (ℝ × ℝ)) => gridWalshIntegrand ε Φ t p.1 (hGrid t p.1) p.2) = H := by
    funext p
    by_cases hs : p.2.2.1 ∈ Ioo 0 (t : ℝ)
    · rw [gridWalshIntegrand, dite_eq_left hs, show H p = _ from dite_eq_left (show p ∈ S from hs)]
    · rw [gridWalshIntegrand, dite_eq_right hs, show H p = 0 from dite_eq_right (show p ∉ S from hs)]
  rw [he]
  exact hh

/-- Weighted stochastic Fubini over the early noise in the proof of `eq:phiepsmild`. -/
theorem earlyGridWalsh_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (ε : Ioi (0 : ℝ)) (θ x : ℝ) (t : Ioi (0 : ℝ)) (k : ℤ)
    (hc : 0 < (k : ℝ) * ε) (hct : (k : ℝ) * ε < t)
    (Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ)
    (hm : Measurable (fun p : Ω × Ioi (0 : ℝ) × ℝ => Φ p.2.1 p.2.2 p.1))
    (hGrid : ∀ (t x s y : ℝ) (hst : s < t),
      IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _))
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hheat : IntegrableOn
      (fun y => heat ((t : ℝ) - (k : ℝ) * ε) (x - y) * Real.exp (θ * y)) (Ioi 0))
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hΦ : ∀ (s : Ioi (0 : ℝ)), (s : ℝ) < (k : ℝ) * ε → ∀ z,
      (∫⁻ ω, ENNReal.ofReal (Φ s z ω ^ 2) ∂P) ≤ B * ENNReal.ofReal (Real.exp (2 * θ * z)))
    (D : ℝ → Ω → ℝ) (hD : Measurable (Function.uncurry D)) :
    let c : Ioi (0 : ℝ) := ⟨(k : ℝ) * ε, hc⟩
    let ν := P.prod (volume : Measure (ℝ × ℝ))
    let K := fun y : ℝ => gridWalshIntegrand ε Φ c y (hGrid c y)
    (∀ y : ℝ, 0 < y → ∃ X : walshDomain P 0 (noiseFiltration P W 0),
      ((X : Lp ℝ 2 ν) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[ν] K y ∧
      (J X : Ω → ℝ) =ᵐ[P] D y) →
    let A := fun y : ℝ => GPlusGrid ε t x c y hct (hGrid t x c y hct)
    ∃ X : walshDomain P 0 (noiseFiltration P W 0),
      ((X : Lp ℝ 2 ν) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[ν]
        (fun p => if p.2.1 ∈ Ioo 0 (c : ℝ) then gridWalshIntegrand ε Φ t x (hGrid t x) p else 0) ∧
      ∀ᵐ ω ∂P, IntegrableOn (fun y => A y * D y ω) (Ioi 0) ∧
        (J X : Ω → ℝ) ω = ∫ y in Ioi 0, A y * D y ω := by
  classical
  intro c ν K hprev A
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (y : ℝ) (p : Ω × ℝ × ℝ) := A y * gridWalshIntegrand ε Φ c y (hGrid c y) p
  let Ψ (y : ℝ) (ω : Ω) := A y * D y ω
  let w (y : ℝ) := heat ((t : ℝ) - c) (x - y) * Real.exp (θ * y)
  have hA : Measurable A :=
    (measurable_gridHeat_endpoints ε c ⟨t, hct⟩ (fun y z => hGrid t z c y hct)).comp
      (f := fun y : ℝ => (y, x)) (measurable_id.prodMk measurable_const)
  have hΨ : Measurable (Function.uncurry Ψ) := (hA.comp measurable_fst).mul hD
  have hF : Measurable (Function.uncurry F) :=
    (hA.comp measurable_fst).mul (measurable_gridWalsh_family ε c Φ hm hGrid)
  have hw : Measurable w :=
    (measurable_heat.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
      ((measurable_const.mul measurable_id).exp)
  have hw0 (y : ℝ) : 0 < w y := mul_pos (HeatKernel.heat_pos (sub_pos.2 hct) _) (Real.exp_pos _)
  have hwfin : (∫⁻ y, ENNReal.ofReal (w y) ∂μ) < ⊤ := hheat.lintegral_lt_top
  have hFD : ∀ᵐ y ∂μ, ∃ X : walshDomain P 0 (noiseFiltration P W 0),
      ((X : Lp ℝ 2 ν) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[ν] F y ∧ (J X : Ω → ℝ) =ᵐ[P] Ψ y := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    obtain ⟨X, hX, hvalue⟩ := hprev y hy
    refine ⟨A y • X, ?_, ?_⟩
    · change (⇑(A y • (X : Lp ℝ 2 ν))) =ᵐ[ν] F y
      filter_upwards [Lp.coeFn_smul (A y) (X : Lp ℝ 2 ν), hX] with p h1 h2
      exact h1.trans (congrArg (A y * ·) h2)
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul (A y) (J X), hvalue] with ω h1 h2
      exact h1.trans (congrArg (A y * ·) h2)
  -- Free-heat domination and the exponential moment bound give the Fubini weight.
  obtain ⟨C, hC, hNorm⟩ := exists_gridWalsh_sq_bound P ε c θ Φ hm B hB hΦ hGrid
  have hroot (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have hweight : ∀ᵐ y ∂μ, (∫⁻ q, ‖F y q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (w y) * C ^ (1 / 2 : ℝ) := ae_of_all _ fun y => by
    obtain ⟨ha0, ha⟩ := Classical.choose_spec (gridHeatWeight_integrableOn_and_bounds ε t x c y hct)
    change 0 ≤ A y at ha0
    change A y ≤ heat ((t : ℝ) - c) (x - y) at ha
    have hmeas : Measurable (gridWalshIntegrand ε Φ c y (hGrid c y)) :=
      (measurable_gridWalsh_family ε c Φ hm hGrid).comp (f := fun p => (y, p))
      measurable_prodMk_left
    have he (q : Ω × ℝ × ℝ) : ‖F y q‖ₑ ^ 2 =
        ENNReal.ofReal (A y) ^ 2 * ‖gridWalshIntegrand ε Φ c y (hGrid c y) q‖ₑ ^ 2 := by
      unfold F
      rw [enorm_mul, mul_pow, Real.enorm_of_nonneg ha0]
    simp_rw [he]
    rw [lintegral_const_mul _ (hmeas.enorm.pow_const 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hroot]
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hNorm y) (by norm_num))).trans ?_
    have hE : (ENNReal.ofReal (Real.exp (2 * θ * y))) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.exp (θ * y)) := by
      rw [show 2 * θ * y = (2 : ℕ) * (θ * y) by push_cast; ring, Real.exp_nat_mul,
        ENNReal.ofReal_pow (Real.exp_pos _).le, hroot]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hE,
      show ENNReal.ofReal (w y) = ENNReal.ofReal (heat ((t : ℝ) - c) (x - y)) *
        ENNReal.ofReal (Real.exp (θ * y)) from ENNReal.ofReal_mul (HeatKernel.heat_nonneg _ _)]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul' (ENNReal.ofReal_le_ofReal ha)
        (le_rfl (a := ENNReal.ofReal (Real.exp (θ * y)) * C ^ (1 / 2 : ℝ)))
  -- The closed Walsh domain and the isometry give the interchanged integral.
  obtain ⟨_, hΨint, X, hX, hvalue⟩ := exists_integral_mem_of_isometry_of_weight P _ (isClosed_walshDomain P 0 _)
    J μ w hw hw0 hwfin F hF Ψ hΨ hFD _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC.ne) hweight
  refine ⟨X, ?_, hΨint.and hvalue⟩
  · filter_upwards [hX] with p hp
    rw [hp]
    by_cases hs : p.2.1 ∈ Ioo 0 (c : ℝ)
    · have ht' : p.2.1 ∈ Ioo 0 (t : ℝ) := ⟨hs.1, hs.2.trans hct⟩
      obtain ⟨_, _, _, _, he⟩ := GPlusGrid_comp ε t x p.2.1 p.2.2 k hs.2 hct
      have hEq z : F z p = (A z * GPlusGrid ε c z p.2.1 p.2.2 hs.2
          (hGrid c z p.2.1 p.2.2 hs.2)) * Φ ⟨p.2.1, hs.1⟩ p.2.2 p.1 := by
        unfold F
        rw [gridWalshIntegrand, dite_eq_left hs, mul_assoc]
      simp_rw [hEq]
      rw [integral_mul_const, ite_eq_left hs, gridWalshIntegrand, dite_eq_left ht']
      exact congrArg (· * Φ ⟨p.2.1, hs.1⟩ p.2.2 p.1) he
    · have hz z : F z p = 0 := by unfold F; rw [gridWalshIntegrand, dite_eq_right hs, mul_zero]
      simp only [hz, integral_zero, ite_eq_right hs]

end PathLaws.KS

end
