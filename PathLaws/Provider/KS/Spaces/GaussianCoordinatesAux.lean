module

public import GreensCDRP.Topology.Provider.CKPZTopologyEq
public import GreensCDRP.Topology.CICM.Basic
public import GreensCDRP.Topology.CICM.Coordinates
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
import PathLaws.Measure.Scheffe
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

namespace PathLaws.Provider

open Filter MeasureTheory Topology
open scoped ENNReal

open GreensCDRP

/-- The coordinate characterization `ckpz_topology_eq_inf_compact_open_gaussian_integrals`
reduces CKPZ continuity to its compact-open and Gaussian coordinates. -/
theorem continuous_ckpz_of_coordinates {α : Type*} [TopologicalSpace α]
    (F : α → ↥ckpz)
    (hc : Continuous (fun z => (⟨(F z).1, (F z).2.1⟩ : C(ℝ, ℝ))))
    (hg : ∀ a : {a : ℝ // 0 < a}, Continuous (fun z => ∫ x : ℝ,
      Real.exp (-(a.1 * x ^ 2)) * Real.exp ((F z).1 x))) :
    Continuous[_, ckpzTopology] F := by
  apply continuous_iff_le_induced.mpr
  rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2,
    induced_inf, induced_iInf, induced_compose]
  apply le_inf
  · exact continuous_iff_le_induced.mp hc
  · apply le_iInf
    intro a
    rw [induced_compose]
    exact continuous_iff_le_induced.mp (hg a)

/-- The reciprocal coordinate in `cicmTopology_le_induced_inv` is continuous for any
compact-open continuous family of CICM densities. -/
theorem continuous_cicm_inverse_of_compactOpen {α : Type*} [TopologicalSpace α]
    (F : α → ↥cicm)
    (hc : Continuous (fun z => (⟨(F z).1, (F z).2.1⟩ : C(ℝ, ℝ)))) :
    Continuous (fun z => (⟨fun x => ((F z).1 x)⁻¹,
      (F z).2.1.inv₀ (fun x => (F z).2.2.1 x |>.ne')⟩ : C(ℝ, ℝ))) := by
  -- Joint evaluation is continuous on the locally compact spatial domain.
  have he : Continuous (fun p : α × ℝ => (F p.1).1 p.2) :=
    (hc.comp continuous_fst).eval continuous_snd
  -- Positivity allows pointwise inversion of the joint map before currying.
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact he.inv₀ (fun p => ((F p.1).2.2.1 p.2).ne')

/-- The value and Gaussian coordinates of `cicmTopology` suffice for continuity,
since the reciprocal coordinate follows from the value coordinate. -/
theorem continuous_cicm_of_coordinates {α : Type*} [TopologicalSpace α]
    (F : α → ↥cicm)
    (hc : Continuous (fun z => (⟨(F z).1, (F z).2.1⟩ : C(ℝ, ℝ))))
    (hg : ∀ a : {a : ℝ // 0 < a}, Continuous (fun z => ∫ x : ℝ,
      Real.exp (-(a.1 * x ^ 2)) * (F z).1 x)) :
    Continuous[_, cicmTopology] F := by
  have hi := continuous_cicm_inverse_of_compactOpen F hc
  apply continuous_iff_le_induced.mpr
  rw [cicmTopology, induced_inf, induced_inf, induced_iInf, induced_compose, induced_compose]
  refine le_inf (le_inf (continuous_iff_le_induced.mp hc) (continuous_iff_le_induced.mp hi)) ?_
  apply le_iInf
  intro a
  rw [induced_compose]
  exact continuous_iff_le_induced.mp (hg a)

private theorem shifted_gaussian_le (a c x : ℝ) (ha : 0 ≤ a) :
    Real.exp (-(a * (x - c) ^ 2)) ≤
      Real.exp (a * c ^ 2) * Real.exp (-((a / 2) * x ^ 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg ha (sq_nonneg (x - 2 * c))
  nlinarith

private theorem integrable_shifted_gaussian_mul (f : ↥cicm) (c a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-(a * (x - c) ^ 2)) * f.1 x) := by
  have hw : Continuous (fun x : ℝ => Real.exp (-(a * (x - c) ^ 2))) := by fun_prop
  -- A wider Gaussian from CICM membership dominates the shifted integrand.
  refine ((integrable_cicm f (half_pos ha)).const_mul (Real.exp (a * c ^ 2))).mono'
    (hw.mul f.2.1).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (f.2.2.1 x).le), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shifted_gaussian_le a c x ha.le) (f.2.2.1 x).le

/-- S, eq. (taudef) defines translation. The wider-Gaussian argument proving that
translation preserves CICM is a Lean derivation using the topology inputs in S, lines 802–807. -/
theorem cicm_translate_mem (c : ℝ) (f : ↥cicm) :
    (fun x => f.1 (c + x)) ∈ cicm := by
  refine ⟨f.2.1.comp (continuous_const.add continuous_id), fun x => f.2.2.1 (c + x),
    fun a ha => ?_⟩
  let g : ℝ → ℝ := fun x => Real.exp (-(a * (x - c) ^ 2)) * f.1 x
  have hg : Integrable g := integrable_shifted_gaussian_mul f c a ha
  have hn : ∀ᵐ x ∂volume, 0 ≤ g x :=
    Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (f.2.2.1 x).le
  -- Translate Lebesgue measure to put the shift in the Gaussian.
  calc
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (g (c + x)) := by
      simp only [g, add_sub_cancel_left]
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (g x) :=
      lintegral_add_left_eq_self (fun x => ENNReal.ofReal (g x)) c
    _ < ∞ := (hasFiniteIntegral_iff_ofReal hn).mp hg.2

private theorem tendsto_integral_norm_sub_of_tendsto_integral
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ t, Integrable (F t)) (hf : Integrable f)
    (hFn : ∀ t x, 0 ≤ F t x) (hfn : ∀ x, 0 ≤ f x)
    (hp : ∀ x, Tendsto (fun t => F t x) l (𝓝 (f x)))
    (hm : Tendsto (fun t => ∫ x, F t x) l (𝓝 (∫ x, f x))) :
    Tendsto (fun t => ∫ x, ‖F t x - f x‖) l (𝓝 0) := by
  -- Apply Scheffé's lemma to each sequence converging along the filter.
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro u hu
  have h := PathLaws.tendsto_integral_abs_sub_of_ae_tendsto_of_integral_tendsto
    volume (fun n => F (u n)) f (fun n => hF (u n)) hf
    (fun n => Eventually.of_forall (hFn (u n))) (Eventually.of_forall hfn)
    (Eventually.of_forall fun x => (hp x).comp hu) (hm.comp hu)
  simpa only [Function.comp_def, Real.norm_eq_abs] using h.2

/-- S, eq. (taudef) defines translation. This Lean derivation uses a wider Gaussian to
prove continuity of its Gaussian coordinate under compact-open and mass continuity;
the topology and exp/log inputs are described in S, lines 802–807. -/
theorem continuous_cicm_translated_gaussian {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] (c : α → ℝ) (F : α → ↥cicm)
    (hc : Continuous c)
    (hF : Continuous (fun t => (⟨(F t).1, (F t).2.1⟩ : C(ℝ, ℝ))))
    {a : ℝ} (ha : 0 < a)
    (hm : Continuous (fun t => ∫ x, Real.exp (-((a / 2) * x ^ 2)) * (F t).1 x)) :
    (∀ t, Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * (F t).1 (c t + x))) ∧
    Continuous (fun t => ∫ x : ℝ, Real.exp (-(a * x ^ 2)) * (F t).1 (c t + x)) := by
  let W := fun x : ℝ => Real.exp (-((a / 2) * x ^ 2))
  let S := fun t x => Real.exp (-(a * (x - c t) ^ 2))
  have hi (t u : α) : Integrable (fun x => S t x * (F u).1 x) :=
    integrable_shifted_gaussian_mul (F u) (c t) a ha
  have hi' (t : α) : Integrable (fun x => W x * (F t).1 x) :=
    integrable_cicm (F t) (half_pos ha)
  refine ⟨fun t => integrable_cicm ⟨_, cicm_translate_mem (c t) (F t)⟩ ha, ?_⟩
  -- Change variables in each Gaussian integral using translation invariance.
  have heq (t : α) : (∫ x : ℝ, Real.exp (-(a * x ^ 2)) * (F t).1 (c t + x)) =
      ∫ x, S t x * (F t).1 x := by
    simpa only [S, add_sub_cancel_left] using
      (integral_add_left_eq_self (fun x => S t x * (F t).1 x) (c t))
  simp_rw [heq]
  rw [continuous_iff_continuousAt]
  intro t₀
  -- Nearby shifts have a common bound, measured against the wider Gaussian.
  let K := Real.exp (a * (|c t₀| + 1) ^ 2)
  have hnear : ∀ᶠ t in 𝓝 t₀, ∀ x, S t x ≤ K * W x := by
    have hcs : Continuous (fun t => |c t|) := hc.abs
    filter_upwards [hcs.continuousAt (gt_mem_nhds (lt_add_one |c t₀|))] with t ht
    intro x
    refine (shifted_gaussian_le a (c t) x ha.le).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    have ht' : |c t| ≤ |c t₀| + 1 := le_of_lt ht
    rw [← sq_abs (c t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht' _) ha.le
  -- Continuity of the wider mass upgrades pointwise convergence to weighted L¹ convergence.
  have hL : Tendsto (fun t => ∫ x, ‖W x * (F t).1 x - W x * (F t₀).1 x‖) (𝓝 t₀) (𝓝 0) := by
    have hn (t : α) (x : ℝ) : 0 ≤ W x * (F t).1 x :=
      mul_nonneg (Real.exp_pos _).le ((F t).2.2.1 x).le
    refine tendsto_integral_norm_sub_of_tendsto_integral hi' (hi' t₀) hn (hn t₀)
      (fun x => ?_) hm.continuousAt
    exact (continuous_const.mul ((continuous_eval_const x).comp hF)).continuousAt
  -- The common bound makes the error from replacing the varying density tend to zero.
  have hd : Tendsto (fun t => (∫ x, S t x * (F t).1 x) - (∫ x, S t x * (F t₀).1 x))
      (𝓝 t₀) (𝓝 0) := by
    have hb : Tendsto (fun t => K * ∫ x, ‖W x * (F t).1 x - W x * (F t₀).1 x‖)
        (𝓝 t₀) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hL
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hnear] with t ht
    rw [← integral_sub (hi t t) (hi t t₀)]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono ((hi t t).sub (hi t t₀)).norm
      (((hi' t).sub (hi' t₀)).norm.const_mul K)
    intro x
    change ‖S t x * (F t).1 x - S t x * (F t₀).1 x‖ ≤
      K * ‖W x * (F t).1 x - W x * (F t₀).1 x‖
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ht x) (norm_nonneg _)
  -- With the density fixed, dominated convergence handles the shifting Gaussian.
  have hs : Tendsto (fun t => ∫ x, S t x * (F t₀).1 x) (𝓝 t₀)
      (𝓝 (∫ x, S t₀ x * (F t₀).1 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => K * (W x * (F t₀).1 x))
      (Eventually.of_forall fun t => (hi t t₀).aestronglyMeasurable) ?_ ((hi' t₀).const_mul K) ?_
    · filter_upwards [hnear] with t ht
      exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le ((F t₀).2.2.1 x).le), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ht x) ((F t₀).2.2.1 x).le
    · exact Eventually.of_forall fun x => by
        have hS : Continuous (fun t => S t x) := by
          dsimp [S]
          fun_prop
        exact (hS.mul continuous_const).continuousAt
  simpa only [ContinuousAt, sub_add_cancel, zero_add] using hd.add hs

end PathLaws.Provider

end
