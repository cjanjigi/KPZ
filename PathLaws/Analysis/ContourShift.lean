module

public import PathLaws.Analysis.ContourShiftAux
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Interval Topology

namespace PathLaws.Analysis

-- Split at zero to use the two exponential half-line integrals.
private lemma integrable_exp_neg_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ => Real.exp (-δ * |t|)) := by
  rw [← integrableOn_univ, ← union_compl_self (Iic (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic hδ 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    simp [abs_of_nonpos ht]
  · rw [compl_Iic]
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp [abs_of_pos ht]

private lemma integrable_of_exp_tail {f : ℝ → ℂ} (hf : Continuous f)
    {R C δ : ℝ} (hδ : 0 < δ) (hb : ∀ t, R < |t| → ‖f t‖ ≤ C * Real.exp (-δ * |t|)) :
    Integrable f := by
  -- Continuity controls the compact middle, and the exponential controls its complement.
  rw [← integrableOn_univ, ← union_compl_self (Icc (-R) R), integrableOn_union]
  refine ⟨hf.continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
  apply ((integrable_exp_neg_mul_abs hδ).const_mul C).integrableOn.mono'
    hf.aestronglyMeasurable
  refine ae_restrict_of_forall_mem measurableSet_Icc.compl fun t ht => ?_
  have hrt : R < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
  exact hb t hrt

/-- The vertical strip version of the rectangle residue theorem, extending
`PathLaws.Whittaker.GustafsonShiftAux.integral_vertical_shift`. Both lines are
parametrized upward with contour differential `I dy`. The vertical edges of
the counterclockwise rectangle contribute `I` times the difference between the
right and left parameter integrals, in that order. The exponential bound outside `K`
makes the horizontal edges vanish in the limit. This gives the limiting step
omitted in the contour prescription of BCF `eq5.11`. Solving for the left
upward contour integral gives the right upward contour integral minus 2πi
times the residue sum. That correction is the sum of the clockwise circle
integrals. -/
theorem integral_vertical_shift_residues {a b : ℝ} (hab : a < b)
    (P : Finset ℂ) {f res : ℂ → ℂ}
    (hp : ∀ p ∈ P, p.re ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f ({z : ℂ | z.re ∈ Icc a b} \ (P : Set ℂ)))
    (hres : ∀ p ∈ P, ∃ g : ℂ → ℂ, g p = res p ∧
      (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g z) ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    {K : Set ℂ} (hK : IsCompact K) {C δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ z : ℂ, z.re ∈ Icc a b → z ∉ K → ‖f z‖ ≤ C * Real.exp (-δ * |z.im|)) :
    Integrable (fun y : ℝ => f (a + y * I)) ∧
      Integrable (fun y : ℝ => f (b + y * I)) ∧
      I * ((∫ y : ℝ, f (b + y * I)) - ∫ y : ℝ, f (a + y * I)) =
        2 * Real.pi * I * ∑ p ∈ P, res p := by
  -- One height bounds the compact exception and every pole.
  obtain ⟨R, hR⟩ := (hK.union P.finite_toSet.isCompact).isBounded.exists_norm_le
  have hheight {z : ℂ} (hz : z ∈ K ∪ (P : Set ℂ)) : |z.im| ≤ R :=
    (abs_im_le_norm z).trans (hR z hz)
  have htail {z : ℂ} (hz : z.re ∈ Icc a b) (ht : R < |z.im|) :
      ‖f z‖ ≤ C * Real.exp (-δ * |z.im|) :=
    hb z hz (fun hk => ht.not_ge (hheight (Or.inl hk)))
  have hline (x : ℝ) (hx : x = a ∨ x = b) :
      Integrable (fun y : ℝ => f (x + y * I)) := by
    refine integrable_of_exp_tail (R := R) (C := C) (δ := δ) ?_ hδ ?_
    · apply hf.continuousOn.comp_continuous (f := fun y : ℝ => (x : ℂ) + y * I) (by fun_prop)
      intro y
      refine ⟨?_, ?_⟩
      · rcases hx with rfl | rfl <;> simp [hab.le]
      · intro hy
        have hm := hp _ hy
        rcases hx with rfl | rfl <;> simp at hm
    · intro y hy
      have hm : ((x : ℂ) + (y : ℂ) * I).re ∈ Icc a b := by
        rcases hx with rfl | rfl <;> simp [hab.le]
      simpa using htail hm (by simpa using hy)
  have hia := hline a (Or.inl rfl)
  have hib := hline b (Or.inr rfl)
  refine ⟨hia, hib, ?_⟩
  -- Both horizontal connectors are bounded by the strip width times the tail envelope.
  have hdecay : Tendsto (fun t : ℝ => C * Real.exp (-δ * t) * (b - a)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))
    simpa only [Function.comp_apply, id_eq, mul_zero, zero_mul] using
      (h.const_mul C).mul_const (b - a)
  have hh (y : ℝ) (hy : R < |y|) :
      ‖∫ x : ℝ in a..b, f (x + y * I)‖ ≤ C * Real.exp (-δ * |y|) * (b - a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab.le)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab.le] at hx
    simpa using htail (z := (x : ℂ) + (y : ℂ) * I)
      (by simpa using Ioc_subset_Icc_self hx) (by simpa using hy)
  have htop : Tendsto (fun t : ℝ => ∫ x : ℝ in a..b, f (x + t * I)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdecay
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_gt_atTop R] with t ht htr
    simpa only [abs_of_nonneg ht] using hh t (by rwa [abs_of_nonneg ht])
  have hbot : Tendsto (fun t : ℝ => ∫ x : ℝ in a..b, f (x - t * I)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdecay
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_gt_atTop R] with t ht htr
    simpa only [abs_neg, abs_of_nonneg ht, ofReal_neg, neg_mul, ← sub_eq_add_neg] using
      hh (-t) (by rwa [abs_neg, abs_of_nonneg ht])
  -- Above the common height the rectangle includes every pole and has a fixed residue sum.
  have heq : ∀ᶠ t : ℝ in atTop,
      (∫ x : ℝ in a..b, f (x - t * I)) - (∫ x : ℝ in a..b, f (x + t * I)) +
        I * (∫ y : ℝ in -t..t, f (b + y * I)) -
        I * (∫ y : ℝ in -t..t, f (a + y * I)) =
        2 * Real.pi * I * ∑ p ∈ P, res p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop R] with t ht htr
    have hpr (p : ℂ) (hp' : p ∈ P) : p ∈ Ioo a b ×ℂ Ioo (-t) t :=
      mem_reProdIm.mpr ⟨hp p hp', abs_lt.mp ((hheight (Or.inr hp')).trans_lt htr)⟩
    have hrect := integral_boundary_rect_eq_sum_residues hab
      (show -t < t by linarith) P hpr (hf.mono (fun z hz =>
        ⟨(mem_reProdIm.mp hz.1).1, hz.2⟩)) hres
    simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using hrect.2.2.2.2
  have hva := intervalIntegral_tendsto_integral hia tendsto_neg_atTop_atBot tendsto_id
  have hvb := intervalIntegral_tendsto_integral hib tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hbot.sub htop).add (hvb.const_mul I)).sub (hva.const_mul I)
  have hfinal := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
  simpa only [sub_self, zero_add, ← mul_sub] using hfinal

/-- The pole-free case of `integral_vertical_shift_residues`, generalizing
`PathLaws.Whittaker.GustafsonShiftAux.integral_vertical_shift` to arbitrary
ordered vertical lines and a compact exception to the tail bound. -/
theorem integral_vertical_shift {a b : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | z.re ∈ Icc a b})
    {K : Set ℂ} (hK : IsCompact K) {C δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ z : ℂ, z.re ∈ Icc a b → z ∉ K → ‖f z‖ ≤ C * Real.exp (-δ * |z.im|)) :
    Integrable (fun y : ℝ => f (a + y * I)) ∧
      Integrable (fun y : ℝ => f (b + y * I)) ∧
      (∫ y : ℝ, f (a + y * I)) = ∫ y : ℝ, f (b + y * I) := by
  obtain ⟨hia, hib, he⟩ := integral_vertical_shift_residues (f := f) (res := fun _ => 0)
    hab ∅ (by simp) (by simpa using hf) (by simp) hK hδ hb
  have hz := (mul_eq_zero.mp (by simpa using he)).resolve_left I_ne_zero
  exact ⟨hia, hib, (sub_eq_zero.mp hz).symm⟩

/-- Rotate `integral_vertical_shift_residues` by multiplication by I to obtain
the horizontal strip identity. Both horizontal lines are parametrized from
left to right. The lower integral minus the upper integral has counterclockwise
orientation. The compact exception now leaves a tail bound in the real coordinate. -/
theorem integral_horizontal_shift_residues {c d : ℝ} (hcd : c < d)
    (P : Finset ℂ) {f res : ℂ → ℂ}
    (hp : ∀ p ∈ P, p.im ∈ Ioo c d)
    (hf : DifferentiableOn ℂ f ({z : ℂ | z.im ∈ Icc c d} \ (P : Set ℂ)))
    (hres : ∀ p ∈ P, ∃ g : ℂ → ℂ, g p = res p ∧
      (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g z) ∧
      ∀ᶠ z in 𝓝[≠] p, f z = g z / (z - p))
    {K : Set ℂ} (hK : IsCompact K) {C δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ z : ℂ, z.im ∈ Icc c d → z ∉ K → ‖f z‖ ≤ C * Real.exp (-δ * |z.re|)) :
    Integrable (fun x : ℝ => f (x + c * I)) ∧
      Integrable (fun x : ℝ => f (x + d * I)) ∧
      (∫ x : ℝ, f (x + c * I)) - (∫ x : ℝ, f (x + d * I)) =
        2 * Real.pi * I * ∑ p ∈ P, res p := by
  let e : ℂ ↪ ℂ := ⟨fun z => -I * z, fun _ _ he =>
    mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) he⟩
  let rot (w : ℂ) := I * w
  let F (w : ℂ) := I * f (rot w)
  have hrot (z : ℂ) : rot (e z) = z := by
    change I * (-I * z) = z
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have hrot_inj : Function.Injective rot := fun _ _ he => mul_left_cancel₀ I_ne_zero he
  have hrd : Differentiable ℂ rot := differentiable_id.const_mul I
  -- Transport differentiability and the compact exception through the rotation.
  have hmaps : MapsTo rot ({w : ℂ | w.re ∈ Icc c d} \ (P.map e : Set ℂ))
      ({z : ℂ | z.im ∈ Icc c d} \ (P : Set ℂ)) := by
    intro w hw
    refine ⟨?_, fun hw' => hw.2 ?_⟩
    · change (rot w).im ∈ Icc c d
      exact (I_mul_im w).symm ▸ hw.1
    · exact Finset.mem_map.mpr ⟨rot w, hw', hrot_inj (hrot (rot w))⟩
  have hdiff : DifferentiableOn ℂ F ({w : ℂ | w.re ∈ Icc c d} \ (P.map e : Set ℂ)) :=
    (hf.comp hrd.differentiableOn hmaps).const_mul I
  have hpp (w : ℂ) (hw : w ∈ P.map e) : w.re ∈ Ioo c d := by
    obtain ⟨p, hp', rfl⟩ := Finset.mem_map.mp hw
    rw [← I_mul_im (e p)]
    change (rot (e p)).im ∈ Ioo c d
    rw [hrot]
    exact hp p hp'
  -- The factor I in F is the contour differential, so each residue is unchanged.
  have hrr (w : ℂ) (hw : w ∈ P.map e) : ∃ G : ℂ → ℂ, G w = res (rot w) ∧
      (∀ᶠ u in 𝓝 w, DifferentiableAt ℂ G u) ∧
      ∀ᶠ u in 𝓝[≠] w, F u = G u / (u - w) := by
    obtain ⟨p, hp', rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨g, hg, hdg, hfg⟩ := hres p hp'
    have hn : Tendsto rot (𝓝 (e p)) (𝓝 p) := by
      simpa only [hrot] using (hrd.continuous.continuousAt (x := e p)).tendsto
    have hpunct : Tendsto rot (𝓝[≠] (e p)) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hn.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun he => hu (mem_singleton_iff.mpr (hrot_inj
        ((mem_singleton_iff.mp he).trans (hrot p).symm)))
    refine ⟨g ∘ rot, by simpa only [Function.comp_apply, hrot] using hg, ?_, ?_⟩
    · exact (hn.eventually hdg).mono fun u hu => hu.comp u (hrd u)
    · filter_upwards [hpunct.eventually hfg] with u hu
      have hsub : rot u - p = I * (u - e p) := by
        rw [mul_sub, ← show rot (e p) = I * e p from rfl, hrot]
      simp only [F, Function.comp_apply, hu, hsub, ← mul_div_assoc,
        mul_div_mul_left _ _ I_ne_zero]
  have hcompact : IsCompact (e '' K) := hK.image (by
    change Continuous (fun z : ℂ => -I * z)
    fun_prop)
  have hbound (w : ℂ) (hw : w.re ∈ Icc c d) (hk : w ∉ e '' K) :
      ‖F w‖ ≤ C * Real.exp (-δ * |w.im|) := by
    have hk' : rot w ∉ K := fun hm => hk ⟨rot w, hm, hrot_inj (hrot (rot w))⟩
    simpa only [F, rot, norm_mul, norm_I, one_mul, I_mul_re, abs_neg] using
      hb (rot w) ((I_mul_im w).symm ▸ hw) hk'
  obtain ⟨hic, hid, he⟩ := integral_vertical_shift_residues hcd (P.map e) hpp hdiff hrr
    hcompact hδ hbound
  -- The upward vertical parameter becomes the negated real parameter.
  have hparam (x y : ℝ) : rot ((x : ℂ) + y * I) = (-(y : ℂ)) + x * I := by
    change I * ((x : ℂ) + y * I) = _
    rw [mul_add, mul_left_comm I, I_mul_I, mul_neg_one, add_comm, mul_comm I]
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hhor (x : ℝ) (hx : Integrable (fun y : ℝ => F (x + y * I))) :
      Integrable (fun y : ℝ => f (y + x * I)) ∧
        (∫ y : ℝ, F (x + y * I)) = I * (∫ y : ℝ, f (y + x * I)) := by
    have hi := hx.const_mul (-I)
    have hc : (-I) * I = 1 := by rw [neg_mul, I_mul_I, neg_neg]
    simp only [F, hparam, ← mul_assoc, hc, one_mul] at hi
    refine ⟨?_, ?_⟩
    · apply (hneg.integrable_comp_emb measurableEmbedding_neg
        (g := fun y : ℝ => f (y + x * I))).mp
      change Integrable (fun y : ℝ => f (((-y : ℝ) : ℂ) + x * I))
      simpa only [ofReal_neg] using hi
    · rw [show (fun y : ℝ => F (x + y * I)) =
          (fun y : ℝ => I * f (-(y : ℂ) + x * I)) by simp only [F, hparam],
        integral_const_mul]
      have hreflect := hneg.integral_comp measurableEmbedding_neg (fun y : ℝ => f (y + x * I))
      simpa only [Function.comp_apply, ofReal_neg] using congrArg (I * ·) hreflect
  obtain ⟨hci, hc⟩ := hhor c hic
  obtain ⟨hdi, hd⟩ := hhor d hid
  refine ⟨hci, hdi, ?_⟩
  rw [hc, hd, ← mul_sub, ← mul_assoc, I_mul_I, neg_one_mul, neg_sub, Finset.sum_map] at he
  simpa only [Function.comp_apply, hrot] using he

end PathLaws.Analysis
