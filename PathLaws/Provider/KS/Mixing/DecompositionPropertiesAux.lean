module

public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.Mixing.Decomposition
import PathLaws.Measure.Scheffe
import PathLaws.Provider.KS.Mixing.DecompositionMem
import PathLaws.Provider.KS.Spaces.GaussianCoordinates

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory
open scoped Topology PathLaws.KS.SpaceInstances

private theorem continuous_gaussian_integral_mul
    (q : ℝ → ℝ) (hq : Continuous q) (hbound : ∀ x, |q x| ≤ 2)
    (a : ℝ) (ha : 0 < a) :
    (∀ f : ↥cicm, Integrable (fun x : ℝ => q x * (Real.exp (-(a * x ^ 2)) * f.1 x))) ∧
      Continuous[cicmTopology, _] (fun f : ↥cicm =>
        ∫ x : ℝ, q x * (Real.exp (-(a * x ^ 2)) * f.1 x)) := by
  let _ : TopologicalSpace ↥cicm := cicmTopology
  let _ : PolishSpace ↥cicm := GreensCDRP.Provider.cicm_topology_polish.2
  let u (f : ↥cicm) (x : ℝ) := Real.exp (-(a * x ^ 2)) * f.1 x
  have hu (f : ↥cicm) : Integrable (u f) := integrable_cicm f ha
  -- Multiplication by a bounded continuous function preserves integrability.
  have hqu (f : ↥cicm) : Integrable (fun x => q x * u f x) :=
    (hu f).bdd_mul hq.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbound x)
  refine ⟨hqu, continuous_iff_seqContinuous.mpr ?_⟩
  intro f g hf
  -- The value coordinate gives pointwise convergence of Gaussian-weighted densities.
  have hval : Continuous (fun f : ↥cicm => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr cicmTopology_le_induced_val
  have hpoint (x : ℝ) : Tendsto (fun n => u (f n) x) atTop (𝓝 (u g x)) :=
    tendsto_const_nhds.mul (((hval.eval continuous_const).tendsto g).comp hf)
  -- The Gaussian coordinate gives convergence of the total masses.
  have hmass : Continuous (fun f : ↥cicm => ∫ x, u f x) :=
    continuous_iff_le_induced.mpr (cicmTopology_le_induced_gauss ⟨a, ha⟩)
  have hnonneg (f : ↥cicm) : 0 ≤ᵐ[volume] u f :=
    Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (f.2.2.1 x).le
  -- Scheffé's lemma turns these two convergences into integrated absolute convergence.
  obtain ⟨hint, hlim⟩ := PathLaws.tendsto_integral_abs_sub_of_ae_tendsto_of_integral_tendsto
    volume (fun n => u (f n)) (u g) (fun n => hu (f n)) (hu g)
    (fun n => hnonneg (f n)) (hnonneg g) (Eventually.of_forall hpoint)
    ((hmass.tendsto g).comp hf)
  -- The bound on the multiplier controls the distance between the new integrals.
  have hdist (n : ℕ) : |(∫ x, q x * u (f n) x) - ∫ x, q x * u g x| ≤
      2 * ∫ x, |u (f n) x - u g x| := by
    rw [← integral_sub (hqu (f n)) (hqu g), ← integral_const_mul]
    calc
      _ ≤ ∫ x, ‖q x * u (f n) x - q x * u g x‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x => q x * u (f n) x - q x * u g x)
      _ ≤ _ := by
        apply integral_mono ((hqu (f n)).sub (hqu g)).norm ((hint n).const_mul 2)
        intro x
        change ‖q x * u (f n) x - q x * u g x‖ ≤ 2 * |u (f n) x - u g x|
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  change Tendsto (fun n => dist (∫ x, q x * u (f n) x) (∫ x, q x * u g x)) atTop (𝓝 0)
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) hdist (by simpa only [mul_zero] using hlim.const_mul 2)

private theorem continuous_decomposition_height (t : ℝ) :
    Continuous (fun f : ↥ckpz =>
      (⟨fun x => f.1 x - Real.log ((Real.exp (t * x) + 1) / 2),
        decomposition_mem_provider f t⟩ : ↥ckpz)) := by
  let q : ℝ → ℝ := fun x => (Real.exp (t * x) + 1) / 2
  have hq : Continuous q := by
    dsimp only [q]
    fun_prop
  have hqpos (x : ℝ) : 0 < q x := by
    dsimp only [q]
    positivity
  have hlog : Continuous (fun x => Real.log (q x)) :=
    hq.log fun x => (hqpos x).ne'
  have hval : Continuous[ckpzTopology, _] (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
    apply continuous_iff_le_induced.mpr
    rw [GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
    exact inf_le_left
  apply PathLaws.Provider.continuous_ckpz_of_coordinates
  · -- Each height is the input with a fixed continuous function subtracted.
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((hval.comp continuous_fst).eval continuous_snd).sub (hlog.comp continuous_snd)
  · intro a
    -- Exponentiation gives the bounded reciprocal multiplier from the log-sum formula.
    have hbound (x : ℝ) : |(q x)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr (hqpos x)), inv_eq_one_div, div_le_iff₀ (hqpos x)]
      dsimp only [q]
      linarith only [Real.exp_pos (t * x)]
    have hm := (continuous_gaussian_integral_mul (fun x => (q x)⁻¹)
      (hq.inv₀ fun x => (hqpos x).ne') hbound a.1 a.2).2
    refine (hm.comp continuous_expCKPZ).congr (fun f => ?_)
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change (q x)⁻¹ * (Real.exp (-(a.1 * x ^ 2)) * Real.exp (f.1 x)) =
      Real.exp (-(a.1 * x ^ 2)) * Real.exp (f.1 x - Real.log (q x))
    rw [Real.exp_sub, Real.exp_log (hqpos x), div_eq_mul_inv]
    ring

/-- The explicit pair in S Lemma 4.1, `lem:A_map`, is measurable by continuity
of its two height coordinates. -/
theorem measurable_decomposition (θ : Set.Ioi (0 : ℝ)) : Measurable (decomposition θ) := by
  -- The measurable-space instances are Borel, as are their subtype restrictions.
  let _ : BorelSpace ↥ckpz := ⟨rfl⟩
  let _ : BorelSpace (↥ckpz × ↥ckpz) := ⟨rfl⟩
  -- Restrict both continuous height maps to the V-shaped input space.
  have hminus := (continuous_decomposition_height (2 * θ.1)).comp
    (continuous_subtype_val : Continuous (Subtype.val : ↥(V θ) → ↥ckpz))
  have hplus := (continuous_decomposition_height (-2 * θ.1)).comp
    (continuous_subtype_val : Continuous (Subtype.val : ↥(V θ) → ↥ckpz))
  -- The accepted pair-membership theorem supplies the restriction to X θ.
  exact ((hminus.prodMk hplus).subtype_mk fun f => decomposition_pair_mem θ f).measurable

/-- The cancellation of the two exponential weights in S Lemma 4.1, `eq:VAid`. -/
theorem decomposition_weight_cancellation (a : ℝ) :
    (1 / ((Real.exp a + 1) / 2) +
      1 / ((Real.exp (-a) + 1) / 2)) / 2 = 1 := by
  have h : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  rw [Real.exp_neg]
  field_simp
  ring

/-- The pointwise log-sum identity in S Lemma 4.1, `eq:VAid`. -/
theorem decomposition_log_sum (a b : ℝ) :
    Real.log ((1 / 2 : ℝ) * Real.exp (b - Real.log ((Real.exp a + 1) / 2)) +
      (1 - (1 / 2 : ℝ)) * Real.exp (b - Real.log ((Real.exp (-a) + 1) / 2))) = b := by
  have hp : 0 < (Real.exp a + 1) / 2 := by positivity
  have hm : 0 < (Real.exp (-a) + 1) / 2 := by positivity
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hp, Real.exp_log hm]
  have hc := decomposition_weight_cancellation a
  have he : (1 / 2 : ℝ) * (Real.exp b / ((Real.exp a + 1) / 2)) +
      (1 - (1 / 2 : ℝ)) * (Real.exp b / ((Real.exp (-a) + 1) / 2)) = Real.exp b := by
    calc
      _ = Real.exp b * ((1 / ((Real.exp a + 1) / 2) +
          1 / ((Real.exp (-a) + 1) / 2)) / 2) := by ring
      _ = Real.exp b := by rw [hc]; ring
  rw [he, Real.log_exp]

/-- The right-inverse identity in S Lemma 4.1, `eq:VAid`. -/
theorem decomposition_mixing_identity (θ : Set.Ioi (0 : ℝ)) (f : ↥(V θ)) :
    mixingV (decomposition θ f).1.1 (decomposition θ f).1.2 = f.1 := by
  -- The two normalized exponential weights sum to one.
  apply Subtype.ext
  funext x
  change Real.log ((1 / 2 : ℝ) * Real.exp (f.1.1 x - Real.log ((Real.exp ((2 * θ.1) * x) + 1) / 2)) +
    (1 - (1 / 2 : ℝ)) * Real.exp (f.1.1 x - Real.log ((Real.exp ((-2 * θ.1) * x) + 1) / 2))) = f.1.1 x
  have h : (-2 * θ.1) * x = -((2 * θ.1) * x) := by ring
  rw [h]
  exact decomposition_log_sum ((2 * θ.1) * x) (f.1.1 x)

end PathLaws.KS

end
