module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
import all PathLaws.Polymer.OCY.OcyQRayShift
import PathLaws.Polymer.OCY.OcyQDetourShift
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorBounds
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringShift
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringInduction
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Counting
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Rectangle
import PathLaws.Macdonald.QPochhammer
import PathLaws.Macdonald.TorusPreliminaries
import Mathlib.Analysis.Complex.Convex
import all PathLaws.Measure.ComplexFredholmSeries
import PathLaws.LastPassage.BrownianFredholmConvergence
import PathLaws.Polymer.OCY.QWhittakerPlancherelProbability
import PathLaws.Polymer.OCY.OcyLaplaceTransformAux
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import all PathLaws.Polymer.OCY.QWhittakerLaplaceAux

@[expose] public section

section
open Complex MeasureTheory Filter Set
open scoped Topology BigOperators Interval
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private abbrev mbLine (f : ℂ → ℂ) (x y : ℝ) := f ((x : ℂ) + (y : ℂ) * I)

-- Move both rays with the existing Cauchy rectangle lemmas. The remaining
-- error is a single vertical line, including its middle segment.
private theorem mbWings (f : ℂ → ℂ) (R d B C : ℝ) (hR : 1 / 2 < R) (hd : 0 < d)
    (hB : R ≤ B)
    (hh : ∀ s : ℂ, R ≤ s.re → s.im ≠ 0 → DifferentiableAt ℂ f s)
    (hb : ∀ x ≥ R, ∀ y : ℝ, d ≤ |y| → ‖mbLine f x y‖ ≤ C * Real.exp (-Real.pi * |y|))
    (hm : IntervalIntegrable (mbV f (1 / 2)) volume (-d) d)
    (he : IntervalIntegrable (mbV f B) volume (-d) d)
    (hu : IntervalIntegrable (mbH f d) volume (1 / 2) B)
    (hl : IntervalIntegrable (mbH f (-d)) volume (1 / 2) B) :
    let F := fun t => f (mellinBarnesLine R d t).1 * (mellinBarnesLine R d t).2
    Integrable F ∧ Integrable (mbLine f B) ∧
    (∫ t, F t) = (∫ y in -d..d, mbV f (1/2) y) - (∫ y in -d..d, mbV f B y) +
      (∫ x in (1/2 : ℝ)..B, mbH f d x) - (∫ x in (1/2 : ℝ)..B, mbH f (-d) x) +
      I * ∫ y, mbLine f B y := by
  intro F
  obtain ⟨hup, hup', eu⟩ := integral_vertical_rect_eq f hB (d := d) (C := C)
    (fun s hs => (hh s hs.1.1 (hd.trans_le hs.2).ne').differentiableWithinAt) (by
      intro x hx y hy
      have hy' : d ≤ y := hy
      simpa only [abs_of_pos (hd.trans_le hy')] using hb x hx.1 y (hy'.trans (le_abs_self _)))
  obtain ⟨hlo, hlo', el⟩ := integral_vertical_rect_below_eq f hB (d := d) (C := C)
    (fun s hs => (hh s hs.1.1 (hs.2.trans_lt (neg_neg_of_pos hd)).ne).differentiableWithinAt) (by
      intro x hx y hy
      have hy' : y ≤ -d := hy
      simpa only [abs_of_neg (hy'.trans_lt (neg_neg_of_pos hd)), neg_mul_neg] using
        hb x hx.1 y ((le_neg.mpr hy').trans (neg_le_abs _)))
  have hmid (x : ℝ) (hi : IntervalIntegrable (mbV f x) volume (-d) d) :
      IntervalIntegrable (mbLine f x) volume (-d) d := by
    simpa only [Pi.neg_def, mbV, mbLine, mul_assoc, I_mul_I, mul_neg_one, neg_neg] using! (hi.mul_const I).neg
  have htop := hu.trans hup'.symm
  have hbot := hl.trans hlo'.symm
  obtain ⟨hi, eq⟩ := bcf_mellinBarnes_integral_segments f R d hR hd (hlo R (left_mem_Icc.mpr hB))
    (hup R (left_mem_Icc.mpr hB)) hbot.symm (by
      have h := hmid _ hm
      unfold mbLine at h
      simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using h) htop
  have hlB := hlo B (right_mem_Icc.mpr hB)
  have huB := hup B (right_mem_Icc.mpr hB)
  have hiB : IntegrableOn (mbLine f B) (Iic d) := by
    rw [← Iic_union_Ioc_eq_Iic (neg_le_self hd.le)]
    exact hlB.union (hmid B he).1
  have hfull : Integrable (mbLine f B) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := d)]
    exact hiB.union huB
  have heB := intervalIntegral.integral_Iic_sub_Iic hlB hiB
  have hsum := integral_add_compl (measurableSet_Iic (a := d)) hfull
  rw [compl_Iic] at hsum
  refine ⟨hi, hfull, ?_⟩
  rw [eq, ← hsum, ← intervalIntegral.integral_add_adjacent_intervals htop hup',
    ← intervalIntegral.integral_add_adjacent_intervals hbot hlo']
  simp only [mbV, mbLine, mbH, intervalIntegral.integral_mul_const, ofReal_div, ofReal_one,
    ofReal_ofNat] at *
  rw [intervalIntegral.integral_symm (1/2) R]
  linear_combination eu + el - I * heB

-- Translation by an integer changes the sign of the sine at most.
private theorem mbGamma_translate (s : ℂ) (n : ℕ) :
    ‖Gamma (-(s+n)) * Gamma (1+(s+n))‖ = ‖Gamma (-s) * Gamma (1+s)‖ := by
  rw [← sub_neg_eq_add (1 : ℂ) (s+n), ← sub_neg_eq_add (1 : ℂ) s,
    Gamma_mul_Gamma_one_sub, Gamma_mul_Gamma_one_sub, mul_neg, mul_neg,
    sin_neg, sin_neg, mul_add, mul_comm (Real.pi : ℂ) (n : ℂ),
    Complex.sin_antiperiodic.add_nat_mul_eq]
  simp

private theorem mbDecay (N : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a r r' R d D : ℝ) (hR : 1/2 < R) (hd : 0 < d) (hD : 0 < D)
    (hgap : ∀ s : ℂ, R ≤ s.re → D ≤ ‖mbZ q (vPoint a r) s - vPoint a r'‖) :
    let f := mbBody N q γ ζ a r r'
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ R, ∀ y : ℝ, (d ≤ |y| ∨ ∃ n, x = mbEdge n) →
      ‖mbLine f x y‖ ≤ (C * Real.exp (Real.log (-ζ.1) * x)) * Real.exp (-Real.pi * |y|) := by
  intro f
  let w := vPoint a r
  let G := fun z => exp ((γ.1 : ℂ) * (z - w)) *
    (qPochhammerInf q z / qPochhammerInf q w) ^ (N+1) * (vTangent r / vC ^ 2)
  have hG : Continuous G := by
    have h := continuous_qPochhammerInf q
    unfold G
    fun_prop
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) ‖w‖).exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨M,hM,_,hΓ⟩ := norm_bcf_mellin_gamma_le d hd
  refine ⟨M * max K 0 / D, by positivity, fun x hx y hy => ?_⟩
  let s := (x : ℂ) + y * I
  have hr : s.re = x := by simp [s]
  have hi : s.im = y := by simp [s]
  have hs : R ≤ s.re := hr.symm ▸ hx
  have hg : ‖Gamma (-s) * Gamma (1+s)‖ ≤ M * Real.exp (-Real.pi * |y|) := by
    rcases hy with hy | ⟨n,hn⟩
    · simpa only [hi] using hΓ s (.inl (by rwa [hi]))
    · have h := hΓ (s-n) (.inr (by simp [hr, hn, mbEdge]))
      rw [← mbGamma_translate (s-n) n, sub_add_cancel, Complex.sub_im, Complex.natCast_im,
        sub_zero, hi] at h
      exact h
  have hz : ‖G (mbZ q w s)‖ ≤ max K 0 := by
    apply le_trans _ (le_max_left K 0)
    apply hK
    rw [Metric.mem_closedBall, dist_zero_right, mbZ, norm_mul, norm_exp, re_ofReal_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (Real.log_neg q.2.1 q.2.2).le (by linarith)))
  have hform : mbLine f x y = Gamma (-s) * Gamma (1+s) * exp ((Real.log (-ζ.1) : ℂ) * s) *
      G (mbZ q w s) / (mbZ q w s - vPoint a r') := by
    change mbBody N q γ ζ a r r' s = _
    simp only [mbBody, G, w, div_eq_mul_inv]
    ring
  rw [hform, norm_div, norm_mul, norm_mul, norm_exp, re_ofReal_mul, hr]
  apply (div_le_div₀ (by positivity : 0 ≤ M * Real.exp (-Real.pi * |y|) *
    Real.exp (Real.log (-ζ.1) * x) * max K 0) (mul_le_mul
      (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le) hz (norm_nonneg _) (by positivity))
        hD (hgap s hs)).trans_eq
  ring

private theorem mbWing_diff (N : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a r r' : ℝ) (s : ℂ) (hs : 0 < s.re) (hi : s.im ≠ 0)
    (hg : mbZ q (vPoint a r) s - vPoint a r' ≠ 0) :
    DifferentiableAt ℂ (mbBody N q γ ζ a r r') s := by
  let m := ⌊s.re⌋₊
  apply (mbCell_diff N m q γ ζ a r r').differentiableAt
  have hlt : |s.re - m| < 1 := by
    exact (abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hs.le))).trans_lt
      (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _))
  have hne : s ≠ (m : ℂ) := fun h => hi (by rw [h, natCast_im])
  exact inter_mem (inter_mem ((isOpen_lt (by fun_prop : Continuous fun z : ℂ => |z.re - m|)
    continuous_const).mem_nhds hlt) ((isOpen_ne_fun (by unfold mbZ; fun_prop :
      Continuous fun z => mbZ q (vPoint a r) z - vPoint a r') continuous_const).mem_nhds hg))
        (isOpen_ne.mem_nhds hne)

private theorem mbEdge_tendsto : Tendsto mbEdge atTop atTop :=
  tendsto_atTop_mono (fun n : ℕ => (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1/2) : (n : ℝ) ≤ mbEdge n)) tendsto_natCast_atTop_atTop

-- For a fixed pair of V points and small parameter the whole remote
-- line is negligible, with a geometric factor independent of height.
private theorem mbClose (N : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a : VVertex) (r r' R d D : ℝ) (hR : 1/2 < R) (hd : 0 < d) (hD : 0 < D)
    (hgap : ∀ s : ℂ, 1/2 ≤ s.re → R ≤ s.re ∨ |s.im| ≤ d →
      D ≤ ‖mbZ q (vPoint a.1 r) s - vPoint a.1 r'‖)
    (hζ : |ζ.1| < oneGap a.1 ^ (N+1)) :
    let f := mbBody N q γ ζ a.1 r r'
    let F := fun t => f (mellinBarnesLine R d t).1 * (mellinBarnesLine R d t).2
    let K := vAbg q (vBody N q γ) a.1 ζ.1
    Integrable F ∧ Summable (fun n : ℕ => K (n,r) (0,r')) ∧
      (∫ t, F t) = ∑' n : ℕ, K (n,r) (0,r') := by
  intro f F K
  have hgap' (s : ℂ) (hs : R ≤ s.re) := hgap s (hR.le.trans hs) (.inl hs)
  have hhol (s : ℂ) (hs : R ≤ s.re) (hi : s.im ≠ 0) := mbWing_diff N q γ ζ a.1 r r' s
    (by linarith) hi (norm_pos_iff.mp (hD.trans_le (hgap' s hs)))
  obtain ⟨C,hC,hdec⟩ := mbDecay N q γ ζ a.1 r r' R d D hR hd hD hgap'
  have hz : -ζ.1 < 1 := (neg_le_abs ζ.1).trans_lt
    (hζ.trans_le (pow_le_one₀ (oneGap_pos a).le (min_le_left _ _)))
  have hl := Real.log_neg (neg_pos.mpr ζ.2) hz
  have hwing (x : ℝ) (hx : R ≤ x) (y : ℝ) (hy : d ≤ |y|) :
      ‖mbLine f x y‖ ≤ C * Real.exp (-Real.pi * |y|) :=
    (hdec x hx y (.inl hy)).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hl.le (by linarith)))) (Real.exp_pos _).le)
  -- The same gap controls all finite residues, including those to the left of R.
  obtain ⟨hi,hs,ht⟩ := mbRectangles_tendsto N q γ a ζ hζ r r' d hd
    (fun s hr hy => norm_pos_iff.mp (hD.trans_le (hgap s hr (.inr hy))))
  simp only [mbEdge, Nat.cast_zero, zero_add] at hi ht
  have hw (n : ℕ) (hn : R ≤ mbEdge n) := mbWings f R d (mbEdge n) C hR hd hn hhol hwing
    (by simpa using (hi 0).1) (hi n).1 (hi n).2.1 (hi n).2.2
  have hevent := mbEdge_tendsto.eventually (eventually_ge_atTop R)
  obtain ⟨n,hn⟩ := hevent.exists
  refine ⟨(hw n hn).1, hs, ?_⟩
  -- Integrating the exponential majorant gives a fixed finite mass.
  have hzero : Tendsto (fun n => ∫ y, mbLine f (mbEdge n) y) atTop (𝓝 0) := by
    have hlim := (Real.tendsto_exp_atBot.comp
      (mbEdge_tendsto.const_mul_atTop_of_neg hl)).const_mul C
    let g := fun y : ℝ => Real.exp (-Real.pi * |y|)
    have hlim' := hlim.mul_const (∫ y, g y)
    rw [mul_zero, zero_mul] at hlim'
    apply squeeze_zero_norm' _ hlim'
    filter_upwards [hevent] with n hn
    change _ ≤ C * Real.exp (Real.log (-ζ.1) * mbEdge n) * ∫ y, g y
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs _ Real.pi_pos).const_mul _)
      (ae_of_all _ fun y => hdec _ hn y (.inr ⟨n,rfl⟩))
  have hlim := ht.add (hzero.const_mul I)
  rw [mul_zero, add_zero] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds
    (hlim.congr' (hevent.mono fun n hn => (hw n hn).2.2.symm))

end
end

section
open Complex MeasureTheory Filter Set
open scoped Topology BigOperators Interval
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

-- Cauchy's estimate on a smaller disk gives an integrable derivative bound
-- from the very same majorant used for the integral.
private theorem mbIntegral_diff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℂ} (hU : IsOpen U) (F : ℂ → X → ℂ) (hm : ∀ z, Measurable (F z))
    (hd : ∀ x, DifferentiableOn ℂ (fun z => F z x) U)
    (g : X → ℝ) (hg : Integrable g μ) (hb : ∀ z ∈ U, ∀ x, ‖F z x‖ ≤ g x) :
    (∀ z ∈ U, Integrable (F z) μ) ∧
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) U := by
  have hi (z) (hz : z ∈ U) := hg.mono' (hm z).aestronglyMeasurable (ae_of_all _ (hb z hz))
  refine ⟨hi, fun z hz => ?_⟩
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp hU z hz
  have hball (w) (hw : w ∈ Metric.ball z (r/2)) : Metric.closedBall w (r/2) ⊆ U := by
    intro v hv
    apply hu
    rw [Metric.mem_ball] at hw ⊢
    rw [Metric.mem_closedBall] at hv
    linarith [dist_triangle v w z]
  let D := fun w x => deriv (fun y => F y x) w
  have hm' : Measurable (D z) := by
    apply measurable_of_tendsto_metrizable' (𝓝[≠] z)
      (f := fun w x => (F w x - F z x) / (w - z)) (fun w => ((hm w).sub (hm z)).div_const _)
    apply tendsto_pi_nhds.mpr
    intro x
    simpa only [slope_fun_def_field] using
      ((hd x).differentiableAt (hU.mem_nhds hz)).hasDerivAt.tendsto_slope
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun x => g x / (r/2)) (Metric.ball_mem_nhds z (half_pos hr))
    (.of_forall fun w => (hm w).aestronglyMeasurable) (hi z hz) hm'.aestronglyMeasurable
    (ae_of_all _ fun x w hw => Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (half_pos hr) ((hd x).diffContOnCl_ball (hball w hw))
      (fun y hy => hb y (hball w hw (Metric.sphere_subset_closedBall hy)) x))
    (hg.div_const _) (ae_of_all _ fun x w hw => ((hd x).differentiableAt
      (hU.mem_nhds (hball w hw (Metric.mem_closedBall_self (half_pos hr).le)))).hasDerivAt)
  exact he.2.differentiableAt.differentiableWithinAt

-- Apply the same argument to every Fredholm coefficient and then use
-- the integrated Hadamard bound for locally uniform convergence.
private theorem mbDet_diff {U : Set ℂ} (hU : IsOpen U) (K : ℂ → ℝ → ℝ → ℂ)
    (hm : ∀ z, Measurable (fun p : ℝ × ℝ => K z p.1 p.2))
    (hd : ∀ x y, DifferentiableOn ℂ (fun z => K z x y) U)
    (g : ℝ → ℝ) (hg : Integrable g) (hg' : ∀ x, 0 ≤ g x)
    (hb : ∀ z ∈ U, ∀ x y, ‖K z x y‖ ≤ g x) :
    (∀ z ∈ U, FredholmSeries volume (K z)) ∧
    DifferentiableOn ℂ (fun z => ∑' m : ℕ, (m.factorial : ℂ)⁻¹ *
      ∫ x, fredholmIntegrand (K z) m x) U := by
  refine ⟨fun z hz => fredholm_series_of_row_bound _ _ (hm z) g hg (hb z hz), ?_⟩
  have hmeas (m) (z) := measurable_fredholmIntegrand (K z) (hm z) m
  have hdiff (m) (x : Fin m → ℝ) : DifferentiableOn ℂ (fun z => fredholmIntegrand (K z) m x) U := by
    intro z hz
    apply AnalyticAt.differentiableWithinAt
    simp only [fredholmIntegrand, Matrix.det_apply', Matrix.of_apply]
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun i _ => (hd (x (σ i)) (x i)).analyticOnNhd hU z hz)
  apply Complex.differentiableOn_tsum_of_summable_norm
    (PathLaws.summable_fredholm_hadamard _ (integral_nonneg hg')) _ hU
  · intro m z hz
    exact (row_coefficient_le volume (K z) g hg hg' m (hmeas m z).aestronglyMeasurable
      (.of_forall fun x i j => hb z hz (x i) (x j))).2
  · intro m
    exact (mbIntegral_diff hU _ (hmeas m) (hdiff m) _ (row_envelope_integral volume g hg hg' m).1
      (fun z hz x => norm_fredholmIntegrand_le (K z) g m x
        (fun i j => hb z hz (x i) (x j)))).2.const_mul _

private def mbStrip (B : ℝ) := {z : ℂ | z.re < B ∧ |z.im| < Real.pi / 2}

private theorem mbStrip_open (B : ℝ) : IsOpen (mbStrip B) :=
  (isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im.abs continuous_const)

private theorem mbStrip_real {B t : ℝ} (ht : t < B) : (t : ℂ) ∈ mbStrip B :=
  ⟨ht, by simp [Real.pi_pos]⟩

-- The identity theorem only needs agreement along the real axis at the left of the strip.
private theorem mbStrip_identity {B c : ℝ} (hc : 0 < c) {F G : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F (mbStrip B)) (hg : DifferentiableOn ℂ G (mbStrip B))
    (he : ∀ t : ℝ, t < B → Real.exp t < c → F t = G t) :
    EqOn F G (mbStrip B) := by
  have hconv : Convex ℝ (mbStrip B) := by
    simp only [mbStrip, abs_lt]
    exact (convex_halfSpace_re_lt B).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  obtain ⟨x,hx⟩ := exists_lt (min B (Real.log c))
  refine (hf.analyticOnNhd (mbStrip_open _)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (mbStrip_open _)) hconv.isPreconnected (mbStrip_real (lt_min_iff.mp hx).1) ?_
  have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_ofReal_iff.mpr nhdsWithin_le_nhds,
      (eventually_mem_nhdsWithin).mono fun y hy => ofReal_injective.ne hy⟩
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with t h
  exact he t (lt_min_iff.mp h).1 ((Real.lt_log_iff_exp_lt hc).mp (lt_min_iff.mp h).2)

private def mbTest (N : ℕ) (q : QParameter) (z : ℂ) (lam : QPartition N) :=
  (qPochhammerInf q (-exp z * (q.1 : ℂ) ^ lam.1 (Fin.last N)))⁻¹

-- On the strip every denominator factor has real part at least one.
private theorem mbTest_diff (N : ℕ) (q : QParameter) (γ : PositiveTime) (B : ℝ) :
    (∀ z ∈ mbStrip B, Integrable (mbTest N q z) (qWhittakerLaw N q γ)) ∧
    DifferentiableOn ℂ (fun z => ∫ lam, mbTest N q z lam ∂(qWhittakerLaw N q γ)) (mbStrip B) := by
  let := (q_whittaker_plancherel_probability N q γ).2
  have hP (z : ℂ) (hz : z ∈ mbStrip B) (k : ℕ) :
      1 ≤ ‖qPochhammerInf q (-exp z * (q.1 : ℂ) ^ k)‖ := by
    apply ge_of_tendsto (PathLaws.Macdonald.tendsto_qPochhammer q _).norm
    apply Eventually.of_forall
    intro n
    rw [qPochhammer, norm_prod]
    apply Finset.one_le_prod₀
    intro l _
    apply le_trans _ (Complex.re_le_norm _)
    rw [neg_mul, neg_mul, sub_neg_eq_add, Complex.add_re, one_re,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.re_mul_ofReal,
      Complex.exp_re]
    have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp hz.2)
    exact le_add_of_nonneg_right (by positivity [q.2.1])
  refine mbIntegral_diff (mbStrip_open B) _ (fun z => measurable_of_countable _) ?_
    (fun _ => 1) (integrable_const _) ?_
  · intro lam z hz
    have he : DifferentiableAt ℂ (fun w => -exp w * (q.1 : ℂ) ^ lam.1 (Fin.last N)) z := by fun_prop
    exact (((differentiable_qPochhammerInf q _).comp z he).inv
      (norm_pos_iff.mp (zero_lt_one.trans_le (hP z hz _)))).differentiableWithinAt
  · intro z hz lam
    rw [mbTest, norm_inv]
    exact inv_le_one_of_one_le₀ (hP z hz _)

private def mbNeg (t : ℝ) : Iio (0 : ℝ) := ⟨-Real.exp t, neg_neg_of_pos (Real.exp_pos t)⟩

private theorem mbTest_real (N : ℕ) (q : QParameter) (t : ℝ) (lam : QPartition N) :
    mbTest N q t lam = (qLaplaceTest N q (mbNeg t) lam : ℂ) := by
  let x := -Real.exp t * q.1 ^ lam.1 (Fin.last N)
  have hr : (starRingEnd ℂ) (qPochhammerInf q x) = qPochhammerInf q x := by
    simpa only [Complex.star_def, Complex.conj_ofReal] using
      (PathLaws.Macdonald.star_qPochhammerInf q (x : ℂ))
  have hh := (Complex.conj_eq_iff_re (z := (qPochhammerInf q x)⁻¹)).mp (by rw [map_inv₀, hr])
  simpa only [mbTest, qLaplaceTest, mbNeg, x, ofReal_neg, ofReal_mul, ofReal_pow, ofReal_exp] using hh.symm

end
end

section
open Complex MeasureTheory Filter Set
open scoped Topology BigOperators Interval
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

-- In log coordinates the parameter change is an entire exponential multiplier.
private def mbComplex (N : ℕ) (q : QParameter) (γ : PositiveTime) (B a : ℝ)
    (R δ : ℝ → ℝ) (z : ℂ) (r r' t : ℝ) :=
  qFredholmIntegrand N q γ (mbNeg B) a R δ r r' t *
    exp ((z - B) * (mellinBarnesLine (R r) (δ r) t).1)

private theorem mbComplex_real (N : ℕ) (q : QParameter) (γ : PositiveTime) (B a : ℝ)
    (R δ : ℝ → ℝ) (u : ℝ) :
    mbComplex N q γ B a R δ u = qFredholmIntegrand N q γ (mbNeg u) a R δ := by
  funext r r' t
  simp only [mbComplex, qFredholmIntegrand, mbNeg, neg_neg, Real.log_exp,
    sub_mul, Complex.exp_sub, div_eq_mul_inv]
  generalize (mellinBarnesLine (R r) (δ r) t).1 = s
  have h := Complex.exp_ne_zero ((B : ℂ) * s)
  field_simp

private theorem mbComplex_meas {X : Type*} [MeasurableSpace X] (N : ℕ) (q : QParameter)
    (γ : PositiveTime) (B a : ℝ) {R δ : ℝ → ℝ} (hR : Continuous R) (hδ : Continuous δ)
    (z : ℂ) {r r' t : X → ℝ} (hr : Measurable r) (hr' : Measurable r') (ht : Measurable t) :
    Measurable (fun x => mbComplex N q γ B a R δ z (r x) (r' x) (t x)) := by
  have hf := measurable_qFredholmIntegrand N q γ (mbNeg B) a R δ (hR.measurable.comp hr)
    (hδ.measurable.comp hr) hr hr' ht
  have hs := measurable_mellinBarnesLine (hR.measurable.comp hr) (hδ.measurable.comp hr) ht
  exact hf.mul (hs.fst.const_mul (z-B)).cexp

private theorem mbLine_im {R d : ℝ} (hR : 1/2 < R) (hd : 0 < d) (t : ℝ) :
    |(mellinBarnesLine R d t).1.im| ≤ |t| + d := by
  by_cases ht : t < 0
  · simp only [mellinBarnesLine, ite_eq_left ht, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_pos hd])
  by_cases ht' : t < 3
  · exact (bcf_ocy_detour_bounds hR.le hd ⟨not_lt.mp ht,ht'⟩).1.2.2.trans
      (le_add_of_nonneg_left (abs_nonneg _))
  · have hy : 0 ≤ t - 3 + d := by linarith
    simp only [mellinBarnesLine, ite_eq_right ht, ite_eq_right (show ¬t < 1 by linarith),
      ite_eq_right (show ¬t < 2 by linarith), ite_eq_right ht', add_im, ofReal_im, mul_I_im,
      ofReal_re, zero_add, abs_of_nonneg hy, abs_of_nonneg (not_lt.mp ht)]
    linarith

-- Half of the Gamma decay absorbs the imaginary part of the log parameter.
private theorem mbComplex_bound (N : ℕ) (q : QParameter) (γ : PositiveTime) (B a : ℝ)
    {R δ : ℝ → ℝ} (ha : qLaplaceContourAdmissible q a R δ)
    (L : ℝ) (hL : ∀ r, δ r ≤ L)
    (g : ℝ → ℝ) (hg : ∀ r r' t : ℝ,
      ‖qFredholmIntegrand N q γ (mbNeg B) a R δ r r' t‖ * (2 / Real.pi) ≤ g r * Real.exp (-Real.pi * |t|))
    (z : ℂ) (hz : z ∈ mbStrip B) (r r' t : ℝ) :
    ‖mbComplex N q γ B a R δ z r r' t‖ ≤
      (g r / (2 / Real.pi) * Real.exp (Real.pi / 2 * L)) * Real.exp (-(Real.pi / 2) * |t|) := by
  let s := (mellinBarnesLine (R r) (δ r) t).1
  have hp : 0 < 2 / Real.pi := by positivity
  have hh := (le_div_iff₀ hp).mpr (hg r r' t)
  have hn : 0 ≤ g r := nonneg_of_mul_nonneg_left
    ((mul_nonneg (norm_nonneg _) hp.le).trans (hg r r' t)) (Real.exp_pos _)
  have hre : 0 ≤ s.re := (by norm_num : (0:ℝ) ≤ 1/2).trans
    (mellinBarnesLine_position (ha r).1 (ha r).2.1 t).1
  have him : |s.im| ≤ |t| + L := (mbLine_im (ha r).1 (ha r).2.1 t).trans
    (add_le_add_right (hL r) _)
  have he : ((z - B) * s).re ≤ Real.pi / 2 * (|t| + L) := by
    rw [Complex.mul_re, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    have ht := (neg_le_abs (z.im * s.im)).trans_eq (abs_mul _ _)
    have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.1.le) hre
    have h₂ := mul_le_mul hz.2.le him (abs_nonneg _) (by positivity : 0 ≤ Real.pi / 2)
    linarith only [ht, h₁, h₂]
  rw [mbComplex, norm_mul, norm_exp]
  apply (mul_le_mul hh (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)).trans_eq
  rw [← div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem mbComplex_diff (N : ℕ) (q : QParameter) (γ : PositiveTime) (B a : ℝ)
    {R δ : ℝ → ℝ} (ha : qLaplaceContourAdmissible q a R δ)
    (hR : Continuous R) (hδ : Continuous δ) (L : ℝ) (hL : ∀ r, δ r ≤ L)
    (g : ℝ → ℝ) (hgi : Integrable g) (hg : ∀ r r' t : ℝ,
      ‖qFredholmIntegrand N q γ (mbNeg B) a R δ r r' t‖ * (2 / Real.pi) ≤ g r * Real.exp (-Real.pi * |t|)) :
    let F := mbComplex N q γ B a R δ
    let K := fun z r r' => ∫ t, F z r r' t
    (∀ z ∈ mbStrip B, ∀ r r', Integrable (F z r r')) ∧
    (∀ z ∈ mbStrip B, FredholmSeries volume (K z)) ∧
    DifferentiableOn ℂ (fun z => ∑' m : ℕ, (m.factorial : ℂ)⁻¹ *
      ∫ x, fredholmIntegrand (K z) m x) (mbStrip B) := by
  intro F K
  let G := fun r => g r / (2 / Real.pi) * Real.exp (Real.pi / 2 * L)
  let E := fun t => Real.exp (-(Real.pi / 2) * |t|)
  have hE : Integrable E := integrable_exp_neg_mul_abs _ (half_pos Real.pi_pos)
  have hG : Integrable G := (hgi.div_const _).mul_const _
  have hb := mbComplex_bound N q γ B a ha L hL g hg
  have hi (r r' : ℝ) := mbIntegral_diff (mbStrip_open B) (fun z => F z r r')
    (fun z => mbComplex_meas N q γ B a hR hδ z (measurable_const (a := r))
      (measurable_const (a := r')) measurable_id)
    (fun t => by unfold F mbComplex; fun_prop) _ (hE.const_mul (G r))
    (fun z hz t => hb z hz r r' t)
  have hm (z : ℂ) : Measurable (fun p : ℝ × ℝ => K z p.1 p.2) := by
    have h := mbComplex_meas N q γ B a hR hδ z
      (measurable_fst.fst : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1))
      measurable_fst.snd measurable_snd
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hnorm (z : ℂ) (hz : z ∈ mbStrip B) (r r' : ℝ) :
      ‖K z r r'‖ ≤ G r * ∫ t, E t := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hE.const_mul _) (ae_of_all _ (hb z hz r r'))
  have h0 := mbStrip_real (show B - 1 < B by linarith)
  exact ⟨fun z hz r r' => (hi r r').1 z hz, mbDet_diff (mbStrip_open B) K hm
    (fun r r' => (hi r r').2) _ (hG.mul_const (∫ t, E t))
    (fun r => (norm_nonneg _).trans (hnorm _ h0 r r)) hnorm⟩

-- BCF abgCor followed by gammasumlemma at each pair of points on the V.
private theorem mbSmall (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : VVertex) (ζ : Iio (0 : ℝ)) (hζ : |ζ.1| < oneGap a.1 ^ (N+1))
    {R δ : ℝ → ℝ} (ha : qLaplaceContourAdmissible q a.1 R δ)
    (D : ℝ) (hD : 0 < D) (hgap : ∀ r r' : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re →
      (R r ≤ s.re ∨ |s.im| ≤ δ r) → D ≤ ‖mbZ q (vPoint a.1 r) s - vPoint a.1 r'‖) :
    Integrable (qLaplaceTest N q ζ) (qWhittakerLaw N q γ) ∧
    ∃ h : ∀ r r', Integrable (qFredholmIntegrand N q γ ζ a.1 R δ r r'),
      ∃ hF : FredholmSeries volume (qFredholmKernel N q γ ζ a.1 R δ h),
        Complex.ofReal (∫ lam, qLaplaceTest N q ζ lam ∂(qWhittakerLaw N q γ)) =
          fredholmDet volume (qFredholmKernel N q γ ζ a.1 R δ h) hF := by
  let K := vAbg q (vBody N q γ) a.1 ζ.1
  let L := fun r r' => ∑' n : ℕ, K (n,r) (0,r')
  obtain ⟨hi, _, _, hL, _, he⟩ := qWhittaker_abg_fredholm N q γ a ζ hζ
  have hc (r r' : ℝ) := mbClose N q γ ζ a r r' (R r) (δ r) D (ha r).1 (ha r).2.1 hD
    (hgap r r') hζ
  have h (r r' : ℝ) : Integrable (qFredholmIntegrand N q γ ζ a.1 R δ r r') := by
    simp_rw [show qFredholmIntegrand N q γ ζ a.1 R δ r r' = _ from
      funext (mbBody_pullback N q γ ζ a.1 r r' R δ)]
    exact (hc r r').1
  have hK : qFredholmKernel N q γ ζ a.1 R δ h = L := by
    funext r r'
    rw [qFredholmKernel]
    simp_rw [mbBody_pullback]
    exact (hc r r').2.2
  refine ⟨hi, h, ?_⟩
  rw [hK]
  exact ⟨hL, he.symm⟩

namespace KPZErgodicity.GridTail

/-- BCF `PlancherelfredThm` at zero drift. The proof replaces the compact residue
argument of BC11 Proposition 3.2.1 cited by `mukprop` by moving nested V contours past string endpoints in order.
Half-integer rectangles replace the arcs of `gammasumlemma`. Analytic continuation
in the logarithm of the negative parameter uses a common contour family. -/
theorem q_whittaker_laplace_fredholm (N : ℕ) (q : QParameter)
    (γ : PositiveTime) (ζ : Iio (0 : ℝ)) (a : Ioo (0 : ℝ) 1) :
    ∃ R δ : ℝ → ℝ, qLaplaceContourAdmissible q a.1 R δ ∧
      ∃ h : ∀ r r', Integrable (qFredholmIntegrand N q γ ζ a.1 R δ r r'),
        ∃ hF : FredholmSeries volume (qFredholmKernel N q γ ζ a.1 R δ h),
          Integrable (qLaplaceTest N q ζ) (qWhittakerLaw N q γ) ∧
          Complex.ofReal (∫ lam, qLaplaceTest N q ζ lam ∂(qWhittakerLaw N q γ)) =
            fredholmDet volume (qFredholmKernel N q γ ζ a.1 R δ h) hF := by
  -- All parameter values use the same closing region and the same contour.
  obtain ⟨R, δ, ha, hR, hδ, ⟨L,hL⟩, ⟨D,hD,hgap⟩, H⟩ := exists_qLaplaceContour_family q a
  obtain ⟨h, _, hF, _⟩ := H N γ ζ
  refine ⟨R, δ, ha, h, hF, integrable_qLaplaceTest N q γ ζ, ?_⟩
  let u := Real.log (-ζ.1)
  let B := u + 1
  have hu : u < B := lt_add_one _
  have hz : mbNeg u = ζ := Subtype.ext (by simp only [mbNeg, u, Real.exp_log (neg_pos.mpr ζ.2), neg_neg])
  -- The right abscissa supplies an integrable majorant on the entire open strip.
  obtain ⟨_, _, _, g, hgi, hg⟩ := H N γ (mbNeg B)
  have htest := mbTest_diff N q γ B
  have hdet := mbComplex_diff N q γ B a.1 ha hR hδ L hL g hgi hg
  have hEq := mbStrip_identity (pow_pos (oneGap_pos a) (N+1)) htest.2 hdet.2.2
  -- Restrict the holomorphic transforms to the real axis, where the exponential is positive.
  have hreal (t : ℝ) : (∫ lam, mbTest N q t lam ∂(qWhittakerLaw N q γ)) =
      Complex.ofReal (∫ lam, qLaplaceTest N q (mbNeg t) lam ∂(qWhittakerLaw N q γ)) := by
    simp_rw [mbTest_real, integral_complex_ofReal]
  have ht := hEq (by
    intro t _ ht
    obtain ⟨_, _, _, he⟩ := mbSmall N q γ a (mbNeg t)
      (by simpa only [mbNeg, abs_neg, abs_of_pos (Real.exp_pos _)] using ht) ha D hD hgap
    simp only [hreal, mbComplex_real]
    exact he) (mbStrip_real hu)
  simp only [hreal, mbComplex_real, hz] at ht
  exact ht

end KPZErgodicity.GridTail
end
end
