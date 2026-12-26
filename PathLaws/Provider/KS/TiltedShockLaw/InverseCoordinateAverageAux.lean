module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaSpatialErgodic
public import Mathlib.MeasureTheory.Integral.IntervalAverage
import PathLaws.Frozen.KS.TiltedShockLaw.LawsOnX0Probability
import PathLaws.Frozen.KS.Spaces.SpatialCenterContinuous
import PathLaws.Provider.KS.TiltedShockLaw.Instances
import ErgodicTheory.Endomorphism.Pointwise
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter MeasureTheory Set Topology
open scoped PathLaws.KS.TiltedShockLawLocal

private theorem block_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ℝ → Ω → Ω)
    (hS : Measurable (Function.uncurry S))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (f : Ω → ℝ) (hfm : Measurable f) (hf : Integrable f μ)
    (a b : ℝ) :
    Integrable (fun p : ℝ × Ω => f (S p.1 p.2))
      ((volume.restrict (Ioc a b)).prod μ) := by
  -- Stationarity identifies the absolute moment in every time slice.
  apply (integrable_prod_iff (hfm.comp hS).aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (fun t => (hpres t).integrable_comp_of_integrable hf), ?_⟩
  have hnorm (t : ℝ) : (∫ p, ‖f (S t p)‖ ∂μ) = ∫ p, ‖f p‖ ∂μ := by
    have hi := integral_map (f := fun p => ‖f p‖) (hpres t).aemeasurable
      hfm.norm.aestronglyMeasurable
    rw [(hpres t).map_eq] at hi
    exact hi.symm
  change Integrable (fun t => ∫ p, ‖f (S t p)‖ ∂μ) _
  simp_rw [hnorm]
  exact integrable_const _

private theorem ae_orbit_intervalIntegrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ℝ → Ω → Ω)
    (hS : Measurable (Function.uncurry S))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (f : Ω → ℝ) (hfm : Measurable f) (hf : Integrable f μ) :
    ∀ᵐ p ∂μ, ∀ a b, IntervalIntegrable (fun t => f (S t p)) volume a b := by
  -- The countable family of symmetric integer intervals covers every compact interval.
  have h (n : ℕ) : ∀ᵐ p ∂μ, IntegrableOn (fun t => f (S t p)) (Ioc (-(n : ℝ)) n) := by
    have hprod := block_integrable μ S hS hpres f hfm hf (-(n : ℝ)) n
    exact ((integrable_prod_iff' hprod.aestronglyMeasurable).mp hprod).1
  filter_upwards [ae_all_iff.2 h] with p hp a b
  obtain ⟨n, hn⟩ := exists_nat_ge (max (max a b) (-(min a b)))
  rw [intervalIntegrable_iff]
  exact (hp n).mono_set (Ioc_subset_Ioc (by linarith [le_max_right (max a b) (-(min a b))])
    ((le_max_left _ _).trans hn))

private theorem real_average_of_nat_average {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) (hnonneg : ∀ x, 0 ≤ g x)
    (h : Tendsto (fun n : ℕ => (∫ t in 0..(n : ℝ), g t) / n) atTop (𝓝 c)) :
    Tendsto (fun T : ℝ => (∫ t in 0..T, g t) / T) atTop (𝓝 c) := by
  -- Bracket the last fractional block by the integrals at the adjacent integers.
  let A (T : ℝ) := ∫ t in 0..T, g t
  have lower : Tendsto (fun T : ℝ => A ⌊T⌋₊ / T) atTop (𝓝 c) := by
    have hlim := (h.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
      (tendsto_nat_floor_div_atTop (R := ℝ))
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hn : (⌊T⌋₊ : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (Nat.floor_pos.mpr hT))
    change A ⌊T⌋₊ / ⌊T⌋₊ * (⌊T⌋₊ / T) = A ⌊T⌋₊ / T
    field_simp
  have upper : Tendsto (fun T : ℝ => A ⌈T⌉₊ / T) atTop (𝓝 c) := by
    have hlim := (h.comp (tendsto_nat_ceil_atTop (α := ℝ))).mul
      (tendsto_nat_ceil_div_atTop (R := ℝ))
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hn : (⌈T⌉₊ : ℝ) ≠ 0 := ne_of_gt (hT.trans_le (Nat.le_ceil T))
    change A ⌈T⌉₊ / ⌈T⌉₊ * (⌈T⌉₊ / T) = A ⌈T⌉₊ / T
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono_interval le_rfl (Nat.cast_nonneg _)
        (Nat.floor_le hT.le) (Eventually.of_forall hnonneg) (hg 0 T)) hT.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono_interval le_rfl hT.le
        (Nat.le_ceil T) (Eventually.of_forall hnonneg) (hg 0 _)) hT.le

private theorem translated_average_limit {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b)
    (h : Tendsto (fun T : ℝ => (∫ t in 0..T, g t) / T) atTop (𝓝 c)) (s : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in 0..T, g (t + s)) / T) atTop (𝓝 c) := by
  -- A translated interval has the same limit after subtracting its fixed initial segment.
  have hshift := h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  have hratio : Tendsto (fun T : ℝ => (T + s) / T) atTop (𝓝 1) := by
    have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.add (tendsto_id.const_div_atTop s)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
    simp [add_div, hT]
  have hlim := (hshift.mul hratio).sub (tendsto_id.const_div_atTop (∫ t in 0..s, g t))
  rw [mul_one, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (-s), eventually_gt_atTop (0 : ℝ)] with T hTs hT
  change (∫ t in 0..(T + s), g t) / (T + s) * ((T + s) / T) -
    (∫ t in 0..s, g t) / T = _
  rw [intervalIntegral.integral_comp_add_right, zero_add,
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hg 0 s) (hg s (T + s)))]
  have hs : T + s ≠ 0 := ne_of_gt (by linarith)
  field_simp

private theorem nonnegative_spatial_average {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ℝ → Ω → Ω)
    (hS : Measurable (Function.uncurry S))
    (hadd : ∀ t s p, S t (S s p) = S (t + s) p)
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (herg : ∀ U : Set Ω, MeasurableSet U →
      (∀ t, S t ⁻¹' U =ᵐ[μ] U) → EventuallyEmptyOrUniv U (ae μ))
    (f : Ω → ℝ) (hfm : Measurable f) (hf : Integrable f μ) (hf₀ : ∀ p, 0 ≤ f p) :
    ∀ᵐ p ∂μ, (∀ a b, IntervalIntegrable (fun t => f (S t p)) volume a b) ∧
      Tendsto (fun T : ℝ => (∫ t in 0..T, f (S t p)) / T)
        atTop (𝓝 (∫ p, f p ∂μ)) := by
  let B (p : Ω) := ∫ t in (0 : ℝ)..1, f (S t p)
  let C := μ[B | MeasurableSpace.invariants (S 1)]
  have hprod := block_integrable μ S hS hpres f hfm hf 0 1
  have hB : B = fun p => ∫ t in Ioc (0 : ℝ) 1, f (S t p) := by
    funext p
    exact intervalIntegral.integral_of_le zero_le_one
  have hBi : Integrable B μ := hB ▸ hprod.integral_prod_right
  have hmean : (∫ p, B p ∂μ) = ∫ p, f p ∂μ := by
    rw [hB, ← integral_integral_swap hprod]
    have hm (t : ℝ) : (∫ p, f (S t p) ∂μ) = ∫ p, f p ∂μ := by
      have hi := integral_map (f := f) (hpres t).aemeasurable hfm.aestronglyMeasurable
      rw [(hpres t).map_eq] at hi
      exact hi.symm
    simp_rw [hm]
    simp
  have hloc := ae_orbit_intervalIntegrable μ S hS hpres f hfm hf
  -- Apply discrete Birkhoff to the unit integral, then telescope the translated blocks.
  have hreal : ∀ᵐ p ∂μ, Tendsto (fun T : ℝ => (∫ t in 0..T, f (S t p)) / T)
      atTop (𝓝 (C p)) := by
    filter_upwards [hloc, ErgodicTheory.tendsto_cesaro_of_measurePreserving μ (S 1)
      (hpres 1) B hBi] with p hp hb
    let A (T : ℝ) := ∫ t in 0..T, f (S t p)
    have hsum (n : ℕ) : (∑ k ∈ Finset.range n, B ((S 1)^[k] p)) = A n := by
      have hshift (k : ℕ) (t : ℝ) : S t ((S 1)^[k] p) = S (t + k) p := by
        induction k generalizing t with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', hadd, ih, Nat.cast_succ, add_right_comm t, add_assoc]
      calc
        _ = ∑ k ∈ Finset.range n, ∫ t in (k : ℝ)..((k : ℝ) + 1), f (S t p) := by
          apply Finset.sum_congr rfl
          intro k _
          simp only [B, hshift]
          simpa only [zero_add, add_comm (1 : ℝ)] using
            (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
              (f := fun t => f (S t p)) (k : ℝ))
        _ = A n := by
          simpa only [A, Nat.cast_zero, Nat.cast_succ] using
            (intervalIntegral.sum_integral_adjacent_intervals
              (a := fun k : ℕ => (k : ℝ)) (n := n) (fun k _ => hp k ((k + 1 : ℕ) : ℝ)))
    simp only [hsum, ← div_eq_inv_mul] at hb
    apply real_average_of_nat_average hp (fun t => hf₀ (S t p))
    exact (tendsto_add_atTop_iff_nat 1).mp hb
  -- The real-time limit is invariant under every translation by uniqueness of limits.
  have hInv (s : ℝ) : C ∘ S s =ᵐ[μ] C := by
    filter_upwards [hreal, hloc, (hpres s).quasiMeasurePreserving.ae hreal] with p hp hpi hs
    have ht := translated_average_limit hpi hp s
    simp only [hadd] at hs
    exact tendsto_nhds_unique hs ht
  have hm : MeasurableSpace.invariants (S 1) ≤ ‹MeasurableSpace Ω› := MeasurableSpace.invariants_le _
  have hCm : Measurable C := stronglyMeasurable_condExp.measurable.mono hm le_rfl
  obtain ⟨c, hc⟩ : ∃ c, C =ᵐ[μ] Function.const Ω c := by
    apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
    intro U hU
    apply eventuallyEmptyOrUniv_iff.mp (herg (C ⁻¹' U) (hCm hU) _)
    intro t
    filter_upwards [hInv t] with p hp
    change (C (S t p) ∈ U) = (C p ∈ U)
    rw [show C (S t p) = C p from hp]
  -- The mean of the conditional expectation is the mean of the unit observable.
  have hcmean : c = ∫ p, f p ∂μ := by
    calc
      c = ∫ _ : Ω, c ∂μ := by simp
      _ = ∫ p, C p ∂μ := (integral_congr_ae hc).symm
      _ = ∫ p, B p ∂μ := integral_condExp hm
      _ = ∫ p, f p ∂μ := hmean
  filter_upwards [hloc, hreal, hc] with p hpi hp hcp
  refine ⟨hpi, ?_⟩
  rwa [show C p = c from hcp, hcmean] at hp

private theorem spatialCenterOnX0_measurable (θ : Ioi (0 : ℝ)) :
    Measurable (Function.uncurry (spatialCenterOnX0 θ)) := by
  have hc : Continuous (Function.uncurry spatialCenterPair) :=
    (spatialCenter_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (spatialCenter_continuous.comp (continuous_fst.prodMk continuous_snd.snd))
  exact (hc.measurable.comp (measurable_fst.prodMk
    (measurable_subtype_coe.comp measurable_snd))).subtype_mk

private theorem spatialCenterOnX0_add (θ : Ioi (0 : ℝ)) (t s : ℝ) (p : X0 θ) :
    spatialCenterOnX0 θ t (spatialCenterOnX0 θ s p) = spatialCenterOnX0 θ (t + s) p := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> funext x <;>
    simp [spatialCenterOnX0, spatialCenterPair, spatialCenterHeight, spatialCenter,
      ← add_assoc, add_comm s t]

/-- The continuous spatial Birkhoff step of Dunlap–Sørensen, `lem:nuhatexpectation`.
Apply `ErgodicTheory.tendsto_cesaro_of_measurePreserving` to unit-block integrals
and identify the limit using `nuTheta_spatial_ergodic`. -/
theorem spatial_pointwise_average (θ : Ioi (0 : ℝ)) (f : X0 θ → ℝ)
    (hfm : Measurable f) (hf : Integrable f (nuThetaOnX0 θ)) :
    ∀ᵐ p ∂nuThetaOnX0 θ,
      (∀ a b, IntervalIntegrable (fun z => f (spatialCenterOnX0 θ z p)) volume a b) ∧
      Tendsto (fun T : ℝ => ⨍ z in 0..T, f (spatialCenterOnX0 θ z p))
        atTop (𝓝 (∫ p, f p ∂nuThetaOnX0 θ)) := by
  let μ := nuThetaOnX0 θ
  let S := spatialCenterOnX0 θ
  let : IsProbabilityMeasure μ := (lawsOnX0_probability θ).1
  have hmeas := spatialCenterOnX0_measurable θ
  have ⟨hpres, herg⟩ := nuTheta_spatial_ergodic θ
  -- Treat the positive and negative parts separately, so fractional pieces are bounded in order.
  let fPlus (p : X0 θ) := max (f p) 0
  let fMinus (p : X0 θ) := max (-f p) 0
  have hmi : Measurable fMinus := hfm.neg.max measurable_const
  have hpi : Measurable fPlus := hfm.max measurable_const
  have hp : Integrable fPlus μ := hf.pos_part
  have hm : Integrable fMinus μ := hf.neg.pos_part
  have hsplit (p : X0 θ) : fPlus p - fMinus p = f p := max_zero_sub_max_neg_zero_eq_self _
  filter_upwards [
    nonnegative_spatial_average μ S hmeas (spatialCenterOnX0_add θ) hpres herg
      fPlus hpi hp (fun p => le_max_right _ _),
    nonnegative_spatial_average μ S hmeas (spatialCenterOnX0_add θ) hpres herg
      fMinus hmi hm (fun p => le_max_right _ _)] with p hPlus hMinus
  refine ⟨fun a b => ?_, ?_⟩
  · simpa only [hsplit] using (hPlus.1 a b).sub (hMinus.1 a b)
  · have hmean : (∫ p, fPlus p ∂μ) - (∫ p, fMinus p ∂μ) = ∫ p, f p ∂μ := by
      rw [← integral_sub hp hm]
      exact integral_congr_ae (Eventually.of_forall hsplit)
    have hlim := hPlus.2.sub hMinus.2
    rw [hmean] at hlim
    refine hlim.congr fun T => ?_
    rw [interval_average_eq_div, sub_zero, ← sub_div,
      ← intervalIntegral.integral_sub (hPlus.1 0 T) (hMinus.1 0 T)]
    exact congrArg (fun v : ℝ => v / T) (intervalIntegral.integral_congr fun z _ => hsplit (S z p))

end PathLaws.KS.TiltedShockLawLocal

end
