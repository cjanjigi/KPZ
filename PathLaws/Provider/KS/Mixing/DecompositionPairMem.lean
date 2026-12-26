module

public import GreensCDRP.Topology.CKPZ.ExpLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import PathLaws.Frozen.KS.Spaces.X
public import PathLaws.Frozen.KS.Spaces.V
public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Provider.KS.Mixing.DecompositionMem

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

/-- The explicit pair has the slopes and increasing difference of S Lemma 4.1,
`lem:A_map`, lines 1927–1928. -/
theorem decomposition_pair_mem_provider (θ : Set.Ioi (0 : ℝ)) (f : ↥(V θ)) :
    (⟨_, decomposition_mem_provider f.1 (2 * θ.1)⟩,
      ⟨_, decomposition_mem_provider f.1 (-2 * θ.1)⟩) ∈ X θ := by
  let a : ℝ := 2 * θ.1
  let L (y : ℝ) := Real.log ((Real.exp y + 1) / 2)
  have ha : 0 < a := mul_pos (by norm_num) θ.2
  -- The two logarithmic corrections differ by the linear tilt.
  have htilt (y : ℝ) : L y = y + L (-y) := by
    have hpos : 0 < (Real.exp (-y) + 1) / 2 := by positivity
    have hmul : (Real.exp y + 1) / 2 =
        Real.exp y * ((Real.exp (-y) + 1) / 2) := by
      have hexp : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
      linarith
    simp only [L, hmul, Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp]
  -- On the nonpositive half-line the correction stays between −log 2 and zero.
  have hbound (y : ℝ) (hy : y ≤ 0) : -Real.log 2 ≤ L y ∧ L y ≤ 0 := by
    have he : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
    have hp : 0 < Real.exp y := Real.exp_pos _
    constructor
    · rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    · rw [← Real.log_one]
      exact Real.log_le_log (by positivity) (by linarith)
  have hsmall (l : Filter ℝ) (t : ℝ)
      (ht : ∀ᶠ x in l, t * x ≤ 0)
      (hi : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) :
      Tendsto (fun x => L (t * x) / x) l (𝓝 0) := by
    apply squeeze_zero_norm'
      (a := fun x : ℝ => Real.log 2 * |x⁻¹|) ?_
    · simpa using hi.abs.const_mul (Real.log 2)
    · filter_upwards [ht] with x hx
      obtain ⟨hl, hu⟩ := hbound _ hx
      rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_of_nonpos hu]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have htop : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  have hbot : ∀ᶠ x : ℝ in atBot, x < 0 := eventually_lt_atBot 0
  -- The V-shaped profile has signed slopes θ and −θ.
  have hfTop : Tendsto (fun x => f.1.1 x / x) atTop (𝓝 θ.1) := by
    refine f.2.1.congr' ?_
    filter_upwards [htop] with x hx using by rw [abs_of_pos hx]
  have hfBot : Tendsto (fun x => f.1.1 x / x) atBot (𝓝 (-θ.1)) := by
    refine f.2.2.neg.congr' ?_
    filter_upwards [hbot] with x hx using by rw [abs_of_neg hx, div_neg, neg_neg]
  have hPlusTop : Tendsto (fun x => (f.1.1 x - L (-a * x)) / x) atTop (𝓝 θ.1) := by
    have hz := hsmall atTop (-a) (htop.mono fun x hx =>
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx.le) tendsto_inv_atTop_zero
    simpa only [← sub_div, sub_zero] using hfTop.sub hz
  have hMinusBot : Tendsto (fun x => (f.1.1 x - L (a * x)) / x) atBot (𝓝 (-θ.1)) := by
    have hz := hsmall atBot a (hbot.mono fun x hx =>
      mul_nonpos_of_nonneg_of_nonpos ha.le hx.le) tendsto_inv_atBot_zero
    simpa only [← sub_div, sub_zero] using hfBot.sub hz
  have hd (x : ℝ) : (f.1.1 x - L (-a * x)) - (f.1.1 x - L (a * x)) = a * x := by
    rw [htilt (a * x), neg_mul]
    ring
  -- The linear tilt transfers the slope to the other component at each end.
  have hMinusTop : Tendsto (fun x => (f.1.1 x - L (a * x)) / x) atTop (𝓝 (-θ.1)) := by
    have h := hPlusTop.sub_const a
    rw [show θ.1 - a = -θ.1 by dsimp [a]; ring] at h
    refine h.congr' ?_
    filter_upwards [htop] with x hx
    apply (eq_div_iff hx.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hx.ne']
    linarith [hd x]
  have hPlusBot : Tendsto (fun x => (f.1.1 x - L (-a * x)) / x) atBot (𝓝 θ.1) := by
    have h := hMinusBot.add_const a
    rw [show -θ.1 + a = θ.1 by dsimp [a]; ring] at h
    refine h.congr' ?_
    filter_upwards [hbot] with x hx
    apply (eq_div_iff hx.ne).2
    rw [add_mul, div_mul_cancel₀ _ hx.ne]
    linarith [hd x]
  have hn : -a = -2 * θ.1 := by dsimp [a]; ring
  rw [hn] at hd hPlusTop hPlusBot
  refine ⟨⟨hMinusTop, hMinusBot, hPlusTop, hPlusBot⟩, ?_⟩
  change StrictMono (fun x => (f.1.1 x - L ((-2 * θ.1) * x)) - (f.1.1 x - L (a * x)))
  simp only [hd]
  exact fun _ _ h => mul_lt_mul_of_pos_left h ha

end PathLaws.KS

end
