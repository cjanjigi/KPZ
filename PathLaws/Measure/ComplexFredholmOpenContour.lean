module

public import PathLaws.Measure.ComplexFredholmSeries
public import PathLaws.Measure.ComplexFredholmSeriesAux
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UnitInterval

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology unitInterval BigOperators

namespace KPZErgodicity.GridTail

noncomputable section

-- The next two private lemmas are from ComplexFredholmSeriesAux. They support
-- the same local primitive argument with the endpoint terms retained.
private theorem intervalIntegral_mul_deriv_eq_sub {γ : ℝ → ℂ} {f F : ℂ → ℂ}
    (hγ : ContinuousOn γ (Icc 0 1))
    (hsmooth : ∃ (m : ℕ) (a : Fin (m + 2) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (m + 1)) = 1 ∧
        ∀ i : Fin (m + 1), ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ)))
    {u v : ℝ} (huv : u ≤ v) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hF : ∀ s ∈ Icc u v, HasDerivAt F (f (γ s)) (γ s))
    (hi : IntervalIntegrable (fun x => f (γ x) * deriv γ x) volume 0 1) :
    (∫ x in u..v, f (γ x) * deriv γ x) = F (γ v) - F (γ u) := by
  obtain ⟨m, a, ha, h₀, h₁, hd⟩ := hsmooth
  -- Clip the smooth pieces to the requested subinterval.
  let b (i : Fin (m + 2)) := max u (min v (a i))
  have hb (i : Fin (m + 2)) : b i ∈ Icc u v := ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
  have hb₀ : b 0 = u := by simp [b, h₀, min_eq_right (hu.trans huv), max_eq_left hu]
  have hb₁ : b (Fin.last (m + 1)) = v := by simp [b, h₁, min_eq_left hv, max_eq_right huv]
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu hv
  have hint {p q : ℝ} (hp : p ∈ Icc u v) (hq : q ∈ Icc u v) :
      IntervalIntegrable (fun x => f (γ x) * deriv γ x) volume p q := by
    refine hi.mono_set ?_
    rw [uIcc_of_le zero_le_one]
    exact (uIcc_subset_Icc hp hq).trans hsub
  have hpiece (i : Fin (m + 1)) :
      (∫ x in b i.castSucc..b i.succ, f (γ x) * deriv γ x) =
        F (γ (b i.succ)) - F (γ (b i.castSucc)) := by
    have hle : b i.castSucc ≤ b i.succ := by
      exact max_le_max_left _ (min_le_min_left _ (ha.monotone (Fin.castSucc_le_succ i)))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F ∘ γ) hle ?_ ?_
      (hint (hb i.castSucc) (hb i.succ))
    · apply (show ContinuousOn F (γ '' Icc u v) from
          fun z ⟨s, hs, he⟩ => he ▸ (hF s hs).continuousAt.continuousWithinAt).comp
        (hγ.mono (Icc_subset_Icc (hb _).1 (hb _).2 |>.trans hsub))
      exact fun z hz => ⟨z, Icc_subset_Icc (hb _).1 (hb _).2 hz, rfl⟩
    · intro x hx
      have hxu := (hb i.castSucc).1.trans_lt hx.1
      have hxv := hx.2.trans_le (hb i.succ).2
      have hax : a i.castSucc < x := by
        by_contra! h
        exact (not_le_of_gt hx.1) (le_max_of_le_right (le_min hxv.le h))
      have hxa : x < a i.succ := by
        exact (lt_max_iff.mp hx.2).resolve_left (not_lt_of_gt hxu) |>.trans_le (min_le_right _ _)
      have hdw := (hd i).differentiableOn one_ne_zero x ⟨hax.le, hxa.le⟩
      have hdx := hdw.differentiableAt (Icc_mem_nhds hax hxa)
      have hFr := (hF x ⟨hxu.le, hxv.le⟩).hasFDerivAt.restrictScalars ℝ
      convert hFr.comp_hasDerivAt x hdx.hasDerivAt using 1
      exact mul_comm _ _
  have htel (i : Fin (m + 2)) :
      (∫ x in b 0..b i, f (γ x) * deriv γ x) = F (γ (b i)) - F (γ (b 0)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint (hb 0) (hb i.castSucc))
        (hint (hb i.castSucc) (hb i.succ)), ih, hpiece]
      abel
  simpa only [hb₀, hb₁] using htel (Fin.last (m + 1))

private theorem integral_lineMap_eq_sub {f F : ℂ → ℂ} {U : Set ℂ}
    (hU : Convex ℝ U) {p q : ℂ} (hp : p ∈ U) (hq : q ∈ U)
    (hf : ContinuousOn f U) (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    (∫ x in (0 : ℝ)..1, f (AffineMap.lineMap p q x) * (q - p)) = F q - F p := by
  let l := AffineMap.lineMap (k := ℝ) p q
  have hl : MapsTo l (Icc 0 1) U := fun x hx =>
    hU.segment_subset hp hq (lineMap_mem_segment ℝ p q hx)
  have hld (x : ℝ) : HasDerivAt l (q - p) x := by
    simpa [l] using
      (AffineMap.hasDerivAt_lineMap (𝕜 := ℝ) (a := p) (b := q) (x := x))
  have hi : IntervalIntegrable (fun x => f (l x) * (q - p)) volume 0 1 :=
    ((hf.comp (fun x _ => (hld x).continuousAt.continuousWithinAt) hl).mul
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have h :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ l) (f' := fun x => f (l x) * (q - p))
      (fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        convert ((hF (l x) (hl hx)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x (hld x) using 1
        exact mul_comm _ _) hi
  simpa only [Function.comp_apply, l, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] using h

/-- The local primitive calculation in `integral_mul_deriv_eq_of_close_closed_contours`
for BCF `TWprop1`, with the two end connectors retained for open contours. -/
theorem integral_mul_deriv_sub_of_close_open_contours (γ₀ γ₁ : ℝ → ℂ) {U : Set ℂ}
    (hc : ∀ γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ)), ContinuousOn γ (Icc 0 1))
    (hsmooth : ∀ γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ)), ∃ (m : ℕ) (a : Fin (m + 2) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (m + 1)) = 1 ∧
        ∀ i : Fin (m + 1), ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ)))
    (ε : ℝ) (hε : 0 < ε)
    (hball : ∀ s ∈ Icc (0 : ℝ) 1, Metric.ball (γ₀ s) (2 * ε) ⊆ U)
    (hclose : ∀ s ∈ Icc (0 : ℝ) 1, dist (γ₁ s) (γ₀ s) < ε)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) :
    let E (s x : ℝ) := f (AffineMap.lineMap (γ₀ s) (γ₁ s) x) * (γ₁ s - γ₀ s)
    (∀ γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ)),
      IntegrableOn (fun x => f (γ x) * deriv γ x) (Icc 0 1)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, IntegrableOn (E s) (Icc 0 1)) ∧
    (∫ x in Icc (0 : ℝ) 1, f (γ₁ x) * deriv γ₁ x) -
      (∫ x in Icc (0 : ℝ) 1, f (γ₀ x) * deriv γ₀ x) =
      (∫ x in Icc (0 : ℝ) 1, E 1 x) - ∫ x in Icc (0 : ℝ) 1, E 0 x := by
  intro E
  have h₀ : γ₀ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ)) := by simp
  have h₁ : γ₁ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ)) := by simp
  have hmaps (γ : ℝ → ℂ) (hγ : γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ))) : MapsTo γ (Icc 0 1) U := by
    intro s hs
    rcases mem_insert_iff.mp hγ with rfl | h
    · exact hball s hs (Metric.mem_ball_self (by positivity))
    · rw [mem_singleton_iff.mp h]
      exact hball s hs ((hclose s hs).trans (by linarith))
  have hi (γ : ℝ → ℂ) (hγ : γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ))) :
      IntegrableOn (fun x => f (γ x) * deriv γ x) (Icc 0 1) := by
    have hfc := hf.continuousOn.comp (hc γ hγ) (hmaps γ hγ)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    exact (integrableOn_deriv_of_piecewise_contDiff γ (hsmooth γ hγ)).bdd_mul
      (hfc.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono hC)
  have hE (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      IntegrableOn (E s) (Icc 0 1) := by
    let V := Metric.ball (γ₀ s) (2 * ε)
    have hseg : MapsTo (AffineMap.lineMap (γ₀ s) (γ₁ s)) (Icc (0 : ℝ) 1) V := by
      intro x hx
      apply (convex_ball _ _).segment_subset
        (Metric.mem_ball_self (by positivity)) (hclose s hs |>.trans (by linarith))
      exact lineMap_mem_segment ℝ _ _ hx
    refine ContinuousOn.integrableOn_compact (μ := volume) isCompact_Icc ?_
    exact ((hf.continuousOn.mono (hball s hs)).comp
      AffineMap.lineMap_continuous.continuousOn hseg).mul continuousOn_const
  refine ⟨hi, hE, ?_⟩
  have hi' (γ : ℝ → ℂ) (hγ : γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ))) :
      IntervalIntegrable (fun x => f (γ x) * deriv γ x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (hi γ hγ)
  -- Partition the first contour so that each piece fits inside a primitive disc.
  let B (s : I) := (fun x : I => γ₀ x) ⁻¹' Metric.ball (γ₀ s) ε
  have hγc : Continuous (fun x : I => γ₀ x) := continuousOn_iff_continuous_domRestrict.mp (hc γ₀ h₀)
  obtain ⟨a, ha₀, ham, ⟨N, ha₁⟩, ha⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := B) (fun _ => Metric.isOpen_ball.preimage hγc)
      (fun s _ => mem_iUnion.mpr ⟨s, Metric.mem_ball_self hε⟩)
  let J (s : ℝ) := ∫ x in (0 : ℝ)..1, E s x
  have hcell (n : ℕ) :
      (∫ x in (a n : ℝ)..a (n + 1), f (γ₁ x) * deriv γ₁ x) -
        (∫ x in (a n : ℝ)..a (n + 1), f (γ₀ x) * deriv γ₀ x) =
        J (a (n + 1)) - J (a n) := by
    obtain ⟨s, hs⟩ := ha n
    have hle : (a n : ℝ) ≤ a (n + 1) := ham (Nat.le_succ n)
    have hsub : Icc (a n : ℝ) (a (n + 1)) ⊆ Icc 0 1 :=
      Icc_subset_Icc (a n).2.1 (a (n + 1)).2.2
    let V := Metric.ball (γ₀ s) (2 * ε)
    have hV (x : ℝ) (hx : x ∈ Icc (a n : ℝ) (a (n + 1))) :
        γ₀ x ∈ V ∧ γ₁ x ∈ V := by
      have h : dist (γ₀ x) (γ₀ s) < ε := hs (a := (⟨x, hsub hx⟩ : I)) hx
      exact ⟨h.trans (by linarith),
        (dist_triangle _ _ _).trans_lt (by linarith [hclose x (hsub hx)])⟩
    have hfV := hf.mono (hball s s.2)
    obtain ⟨F, hF⟩ := hfV.isExactOn_ball
    rw [intervalIntegral_mul_deriv_eq_sub (hc γ₁ h₁) (hsmooth γ₁ h₁) hle
      (a n).2.1 (a (n + 1)).2.2 (fun x hx => hF _ (hV x hx).2) (hi' γ₁ h₁),
      intervalIntegral_mul_deriv_eq_sub (hc γ₀ h₀) (hsmooth γ₀ h₀) hle
      (a n).2.1 (a (n + 1)).2.2 (fun x hx => hF _ (hV x hx).1) (hi' γ₀ h₀)]
    have hE (x : ℝ) (hx : x ∈ Icc (a n : ℝ) (a (n + 1))) :
        J x = F (γ₁ x) - F (γ₀ x) :=
      integral_lineMap_eq_sub (convex_ball _ _) (hV x hx).1 (hV x hx).2 hfV.continuousOn hF
    rw [hE _ ⟨hle, le_rfl⟩, hE _ ⟨le_rfl, hle⟩]
    abel
  -- Interior connectors cancel. The two endpoint connectors give the difference.
  have htel (n : ℕ) :
      (∫ x in (0 : ℝ)..a n, f (γ₁ x) * deriv γ₁ x) -
        (∫ x in (0 : ℝ)..a n, f (γ₀ x) * deriv γ₀ x) =
        J (a n) - J 0 := by
    induction n with
    | zero => simp [ha₀]
    | succ n ih =>
      have hsub (γ : ℝ → ℂ) (hγ : γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ))) :
          (∫ x in (0 : ℝ)..a (n + 1), f (γ x) * deriv γ x) =
            (∫ x in (0 : ℝ)..a n, f (γ x) * deriv γ x) +
              (∫ x in (a n : ℝ)..a (n + 1), f (γ x) * deriv γ x) := by
        symm
        apply intervalIntegral.integral_add_adjacent_intervals
        · exact (hi' γ hγ).mono_set
            (by rw [uIcc_of_le (a n).2.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (a n).2.2)
        · exact (hi' γ hγ).mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (a n).2 (a (n+1)).2)
      rw [hsub γ₁ h₁, hsub γ₀ h₀, add_sub_add_comm, ih, hcell n]
      abel
  have hh := htel N
  rw [ha₁ N le_rfl, show ((1 : I) : ℝ) = 1 from rfl] at hh
  simpa only [J, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] using hh


private theorem ae_open_contour_cube (m : ℕ) :
    ∀ᵐ x : Fin m → ℝ ∂(Measure.pi fun _ => volume.restrict (Icc 0 1)), ∀ i, x i ∈ Icc 0 1 :=
  eventually_all.mpr fun _ =>
    Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)

/-- The Fubini argument in `integral_contour_product_eq` for BCF `TWprop1`
with open contours. In positive degree the coefficient difference is the sum
of the oriented endpoint contributions, one pair for each replaced coordinate. -/
theorem integral_contour_product_sub_of_close {m : ℕ} (γ : Bool → ℝ → ℂ) {U : Set ℂ}
    (hc : ∀ b, ContinuousOn (γ b) (Icc 0 1))
    (hsmooth : ∀ b, ∃ (n : ℕ) (a : Fin (n + 2) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (n + 1)) = 1 ∧
        ∀ i : Fin (n + 1), ContDiffOn ℝ 1 (γ b) (Icc (a i.castSucc) (a i.succ)))
    (ε : ℝ) (hε : 0 < ε)
    (hball : ∀ s ∈ Icc (0 : ℝ) 1, Metric.ball (γ false s) (2 * ε) ⊆ U)
    (hclose : ∀ s ∈ Icc (0 : ℝ) 1, dist (γ true s) (γ false s) < ε)
    (F : (Fin (m + 1) → ℂ) → ℂ) (hF : ContinuousOn F (univ.pi fun _ => U))
    (hslice : ∀ (i : Fin (m + 1)) (z : Fin m → ℂ), (∀ j, z j ∈ U) →
      DifferentiableOn ℂ (fun v => F (i.insertNth v z)) U) :
    let μ := Measure.pi (fun _ : Fin (m + 1) => volume.restrict (Icc 0 1))
    let G (β : Fin (m + 1) → ℝ → ℂ) (x : Fin (m + 1) → ℝ) :=
      F (fun i => β i (x i)) * ∏ i, deriv (β i) (x i)
    let E (s : Bool) : ℝ → ℂ :=
      let p : ℝ := if s then 1 else 0
      AffineMap.lineMap (γ false p) (γ true p)
    let B (i : Fin (m + 1)) (e : Bool) :=
      Function.update (fun j : Fin (m + 1) => γ (decide (j.val < i.val))) i (E e)
    (∀ s : Fin (m + 1) → Bool, Integrable (G (fun i => γ (s i))) μ) ∧
    (∀ i e, Integrable (G (B i e)) μ) ∧
    (∫ x, G (fun _ => γ true) x ∂μ) - (∫ x, G (fun _ => γ false) x ∂μ) =
      ∑ i, ((∫ x, G (B i true) x ∂μ) - ∫ x, G (B i false) x ∂μ) := by
  classical
  intro μ G E B
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let J (β : Fin (m + 1) → ℝ → ℂ) := ∫ x, G β x ∂μ
  have hγ (b : Bool) : MapsTo (γ b) (Icc 0 1) U := by
    intro x hx
    cases b
    · exact hball x hx (Metric.mem_ball_self (by positivity))
    · exact hball x hx ((hclose x hx).trans (by linarith))
  have hE (b : Bool) : MapsTo (E b) (Icc 0 1) U := by
    intro x hx
    let p : ℝ := if b then 1 else 0
    have hp : p ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [p]
    apply hball p hp
    apply (convex_ball _ _).segment_subset
      (Metric.mem_ball_self (by positivity)) ((hclose p hp).trans (by linarith))
    exact lineMap_mem_segment ℝ _ _ hx
  have hEd (b : Bool) (x : ℝ) :
      deriv (E b) x = γ true (if b then 1 else 0) - γ false (if b then 1 else 0) :=
    (AffineMap.hasDerivAt_lineMap (𝕜 := ℝ) (x := x)).deriv
  have hi (s : Fin (m + 1) → Bool) : Integrable (G (fun i => γ (s i))) μ :=
    integrable_contour_product (fun i => γ (s i)) (fun i => hc (s i)) (fun i => hγ (s i))
      (fun i => integrableOn_deriv_of_piecewise_contDiff _ (hsmooth (s i))) F hF
  have hu (s : Fin (m + 1) → Bool) (i : Fin (m + 1)) (e : Bool) :
      Integrable (G (Function.update (fun j => γ (s j)) i (E e))) μ := by
    refine integrable_contour_product _ (fun j => ?_) (fun j => ?_) (fun j => ?_) F hF
    · by_cases h : j = i
      · subst j
        simpa only [Function.update_self] using
          (AffineMap.lineMap_continuous.continuousOn :
            ContinuousOn (E e) (Icc (0 : ℝ) 1))
      · simpa only [Function.update_of_ne h] using hc (s j)
    · by_cases h : j = i
      · subst j
        simpa only [Function.update_self] using hE e
      · simpa only [Function.update_of_ne h] using hγ (s j)
    · by_cases h : j = i
      · subst j
        simp only [Function.update_self]
        rw [funext (hEd e)]
        exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
      · simpa only [Function.update_of_ne h] using
          integrableOn_deriv_of_piecewise_contDiff _ (hsmooth (s j))
  refine ⟨hi, fun i e => hu _ i e, ?_⟩
  -- Fubini leaves all but one variable on the already selected contours.
  have hreplace (s : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
      J (Function.update (fun j => γ (s j)) i (γ true)) -
        J (Function.update (fun j => γ (s j)) i (γ false)) =
      J (Function.update (fun j => γ (s j)) i (E true)) -
        J (Function.update (fun j => γ (s j)) i (E false)) := by
    let β (η : ℝ → ℂ) := Function.update (fun j => γ (s j)) i η
    let f (w : Fin m → ℝ) (v : ℂ) :=
      F (i.insertNth v (fun j => γ (s (i.succAbove j)) (w j)))
    let c (w : Fin m → ℝ) := ∏ j : Fin m, deriv (γ (s (i.succAbove j))) (w j)
    let νm := Measure.pi (fun _ : Fin m => ν)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have he : MeasurePreserving e.symm (ν.prod νm) μ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i).symm e
    have hsplit (η : ℝ → ℂ) (w : Fin m → ℝ) (x : ℝ) :
        G (β η) (i.insertNth (α := fun _ => ℝ) x w) =
          c w * (f w (η x) * deriv η x) := by
      have harg :
          (fun j => β η j (i.insertNth (α := fun _ => ℝ) x w j)) =
            i.insertNth (α := fun _ => ℂ) (η x) (fun j => γ (s (i.succAbove j)) (w j)) := by
        ext j
        revert j
        rw [i.forall_iff_succAbove]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.update_self,
          Function.update_of_ne (Fin.succAbove_ne _ _), β]
        exact ⟨trivial, fun _ => trivial⟩
      change F _ * (∏ j, deriv (β η j) (i.insertNth (α := fun _ => ℝ) x w j)) = _
      rw [harg, i.prod_univ_succAbove]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.update_self,
        Function.update_of_ne (Fin.succAbove_ne _ _), β, c, f]
      ring
    have huγ (b : Bool) : Integrable (G (β (γ b))) μ := by
      convert hi (Function.update s i b) using 2
      ext j x
      by_cases h : j = i
      · subst j
        simp [β]
      · simp [β, Function.update_of_ne h]
    let L (η : ℝ → ℂ) (w : Fin m → ℝ) := ∫ x, G (β η)
      (i.insertNth (α := fun _ => ℝ) x w) ∂ν
    have hfub (η : ℝ → ℂ) (hη : Integrable (G (β η)) μ) :
        Integrable (L η) νm ∧ J (β η) = ∫ w, L η w ∂νm := by
      have hcomp := he.integrable_comp_of_integrable hη
      refine ⟨hcomp.integral_prod_right, ?_⟩
      calc
        _ = ∫ p, (G (β η) ∘ e.symm) p ∂(ν.prod νm) := (he.integral_comp' _).symm
        _ = _ := integral_prod_symm _ hcomp
    obtain ⟨hi₁, h₁⟩ := hfub (γ true) (huγ true)
    obtain ⟨hi₀, h₀⟩ := hfub (γ false) (huγ false)
    obtain ⟨he₁, hE₁⟩ := hfub (E true) (hu s i true)
    obtain ⟨he₀, hE₀⟩ := hfub (E false) (hu s i false)
    change J (β (γ true)) - J (β (γ false)) = J (β (E true)) - J (β (E false))
    rw [h₁, h₀, hE₁, hE₀, ← integral_sub hi₁ hi₀, ← integral_sub he₁ he₀]
    apply integral_congr_ae
    filter_upwards [ae_open_contour_cube m] with w hw
    exact calc
      L (γ true) w - L (γ false) w =
          c w * ((∫ x, f w (γ true x) * deriv (γ true) x ∂ν) -
            ∫ x, f w (γ false x) * deriv (γ false) x ∂ν) := by
        simp only [L, hsplit, integral_const_mul, mul_sub]
      _ = L (E true) w - L (E false) w := by
        have h := integral_mul_deriv_sub_of_close_open_contours (γ false) (γ true)
          (fun g hg => by rcases mem_insert_iff.mp hg with rfl | hg
                          · exact hc false
                          · obtain rfl := mem_singleton_iff.mp hg
                            exact hc true)
          (fun g hg => by rcases mem_insert_iff.mp hg with rfl | hg
                          · exact hsmooth false
                          · obtain rfl := mem_singleton_iff.mp hg
                            exact hsmooth true)
          ε hε hball hclose (f w) (hslice i _ (fun j => hγ _ (hw j)))
        have hend (b : Bool) :
            L (E b) w = c w * ∫ x, f w (E b x) *
              (γ true (if b then 1 else 0) - γ false (if b then 1 else 0)) ∂ν := by
          simp only [L, hsplit, integral_const_mul, hEd]
        rw [hend true, hend false, ← mul_sub, h.2.2]
        simp only [E, ν, ite_true, Bool.false_eq_true, ite_false]
  -- Replace the coordinates in order and telescope the resulting differences.
  let s (k : ℕ) (j : Fin (m + 1)) : Bool := decide (j.val < k)
  let Q (k : ℕ) := J (fun j => γ (s k j))
  have hstep (i : Fin (m + 1)) : Q (i.val + 1) - Q i.val = J (B i true) - J (B i false) := by
    have hupdate (b : Bool) :
        Function.update (fun j => γ (s i.val j)) i (γ b) =
          (fun j => γ (s (i.val + if b then 1 else 0) j)) := by
      ext j x
      by_cases h : j = i
      · subst j
        cases b <;> simp [s]
      · rw [Function.update_of_ne h]
        have hval : j.val ≠ i.val := fun h' => h (Fin.ext h')
        cases b
        · simp
        · have heq : (j.val < i.val) = (j.val < i.val + 1) :=
            propext ⟨fun h' => h'.trans (Nat.lt_succ_self _),
              fun h' => (lt_or_eq_of_le (Nat.le_of_lt_succ h')).resolve_right hval⟩
          simp [s, heq]
    simpa only [hupdate, Bool.false_eq_true, ite_false, ite_true, add_zero, Q, B, s] using
      hreplace (s i.val) i
  have ht : (∑ i : Fin (m + 1), (Q (i.val + 1) - Q i.val)) = Q (m + 1) - Q 0 := by
    rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub Q (m + 1)]
    exact Finset.sum_congr rfl fun i hi => by
      rw [dite_eq_left (Finset.mem_range.mp hi)]
  change J (fun _ => γ true) - J (fun _ => γ false) = ∑ i, (J (B i true) - J (B i false))
  simpa only [Q, s, Fin.is_lt, Nat.not_lt_zero, decide_true, decide_false] using
    ((Finset.sum_congr rfl fun i _ => hstep i).symm.trans ht).symm


/-- BCF `eqFredholm` and the coordinate replacement in
`integral_contour_product_eq`. Affine slice differentiability of the kernel
gives coordinate differentiability of its determinant, including the
diagonal entry where both kernel arguments vary together. -/
theorem fredholmIntegrand_open_contour_slices {m : ℕ} (K : ℂ → ℂ → ℂ) {U : Set ℂ}
    (hK : ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (U ×ˢ U))
    (hline : ∀ p ∈ U ×ˢ U, ∀ d : ℂ × ℂ,
      DifferentiableAt ℂ (fun t : ℂ => K (p.1 + t * d.1) (p.2 + t * d.2)) 0) :
    ContinuousOn (fredholmIntegrand K (m + 1)) (univ.pi fun _ => U) ∧
      ∀ (i : Fin (m + 1)) (z : Fin m → ℂ), (∀ j, z j ∈ U) →
        DifferentiableOn ℂ (fun v => fredholmIntegrand K (m + 1) (i.insertNth v z)) U := by
  classical
  constructor
  · -- Expand the determinant into finite sums and products of continuous entries.
    change ContinuousOn (fun x : Fin (m + 1) → ℂ =>
      (Matrix.of fun j k => K (x j) (x k)).det) _
    simp only [Matrix.det_apply', Matrix.of_apply]
    refine continuousOn_finsetSum _ (fun perm _ => continuousOn_const.mul ?_)
    refine continuousOn_finsetProd _ (fun j _ => ?_)
    have harg : Continuous (fun x : Fin (m + 1) → ℂ => (x (perm j), x j)) :=
      (continuous_apply (perm j)).prodMk (continuous_apply j)
    exact hK.comp harg.continuousOn
      (fun x hx => ⟨mem_univ_pi.mp hx (perm j), mem_univ_pi.mp hx j⟩)
  · intro i z hz
    have hentry (a b : Fin (m + 1)) :
        DifferentiableOn ℂ (fun v : ℂ =>
          K (i.insertNth (α := fun _ => ℂ) v z a) (i.insertNth (α := fun _ => ℂ) v z b)) U := by
      intro v₀ hv₀
      let V := i.insertNth (α := fun _ => ℂ) v₀ z
      let D := i.insertNth (α := fun _ => ℂ) 1 (fun _ => 0)
      have hV : ∀ j, V j ∈ U := by
        rw [i.forall_iff_succAbove]
        exact ⟨by simpa only [V, Fin.insertNth_apply_same] using hv₀,
          fun j => by simpa only [V, Fin.insertNth_apply_succAbove] using hz j⟩
      have hmove (v : ℂ) : ∀ j, i.insertNth (α := fun _ => ℂ) v z j = V j + (v - v₀) * D j := by
        rw [i.forall_iff_succAbove]
        constructor
        · simp only [V, D, Fin.insertNth_apply_same, mul_one]
          ring
        · intro j
          simp only [V, D, Fin.insertNth_apply_succAbove, mul_zero, add_zero]
      have h := hline (V a, V b) ⟨hV a, hV b⟩ (D a, D b)
      have hc : DifferentiableAt ℂ (fun v => K (V a + v * D a) (V b + v * D b)) (v₀ - v₀) := by
        rw [sub_self]
        exact h
      have hshift : DifferentiableAt ℂ (fun v : ℂ => v - v₀) v₀ :=
        (differentiableAt_id (𝕜 := ℂ)).sub_const v₀
      have hcomp := DifferentiableAt.comp (f := fun v : ℂ => v - v₀) (x := v₀) hc hshift
      have heq : (fun v : ℂ =>
          K (i.insertNth (α := fun _ => ℂ) v z a) (i.insertNth (α := fun _ => ℂ) v z b)) =
          ((fun v => K (V a + v * D a) (V b + v * D b)) ∘ fun v => v - v₀) := by
        funext v
        rw [Function.comp_apply, hmove v a, hmove v b]
      rw [heq]
      exact hcomp.differentiableWithinAt
    simp only [fredholmIntegrand, Matrix.det_apply', Matrix.of_apply]
    apply DifferentiableOn.fun_sum
    intro perm _
    apply DifferentiableOn.const_mul
    exact DifferentiableOn.fun_finsetProd (fun j _ => hentry (perm j) j)


private theorem normalized_open_contour_integrand (K : ℂ → ℂ → ℂ) (γ : ℝ → ℂ) (m : ℕ)
    (x : Fin m → ℝ) :
    fredholmIntegrand (contourFredholmKernel K γ) m x =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹)^m *
        (fredholmIntegrand K m (fun i => γ (x i)) * ∏ i, deriv γ (x i)) := by
  -- Factor one normalized tangent per row as in `contour_fredholmIntegrand_eq`.
  let c : ℂ := 2 * Real.pi * Complex.I
  have hmat : (Matrix.of fun i j => contourFredholmKernel K γ (x i) (x j)) =
      Matrix.diagonal (fun i => c⁻¹ * deriv γ (x i)) *
        (Matrix.of fun i j => K (γ (x i)) (γ (x j))) := by
    ext i j
    rw [Matrix.diagonal_mul]
    change K (γ (x i)) (γ (x j)) * deriv γ (x i) / c = _
    rw [Matrix.of_apply, div_eq_mul_inv]
    ring
  rw [fredholmIntegrand, hmat, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change c⁻¹^m * (∏ i, deriv γ (x i)) * fredholmIntegrand K m _ = _
  ring

/-- BCF `eqFredholm` and `TWprop1`. For neighboring open contours the
normalized Fredholm coefficient differs by the sum of the normalized
endpoint corrections. Every coefficient integral in the identity is defined. -/
theorem fredholm_open_contour_coefficient_sub {m : ℕ} (K : ℂ → ℂ → ℂ) (γ : Bool → ℝ → ℂ)
    {U : Set ℂ} (hc : ∀ b, ContinuousOn (γ b) (Icc 0 1))
    (hsmooth : ∀ b, ∃ (n : ℕ) (a : Fin (n + 2) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (n + 1)) = 1 ∧
        ∀ i : Fin (n + 1), ContDiffOn ℝ 1 (γ b) (Icc (a i.castSucc) (a i.succ)))
    (ε : ℝ) (hε : 0 < ε)
    (hball : ∀ s ∈ Icc (0 : ℝ) 1, Metric.ball (γ false s) (2 * ε) ⊆ U)
    (hclose : ∀ s ∈ Icc (0 : ℝ) 1, dist (γ true s) (γ false s) < ε)
    (hK : ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (U ×ˢ U))
    (hline : ∀ p ∈ U ×ˢ U, ∀ d : ℂ × ℂ,
      DifferentiableAt ℂ (fun t : ℂ => K (p.1 + t * d.1) (p.2 + t * d.2)) 0) :
    let μ := Measure.pi (fun _ : Fin (m + 1) => volume.restrict (Icc 0 1))
    let F (b : Bool) := fredholmIntegrand (contourFredholmKernel K (γ b)) (m + 1)
    let B (i : Fin (m + 1)) (e : Bool) :=
      let p : ℝ := if e then 1 else 0
      Function.update (fun j : Fin (m + 1) => γ (decide (j.val < i.val))) i
        (AffineMap.lineMap (γ false p) (γ true p) : ℝ → ℂ)
    let H (i : Fin (m + 1)) (e : Bool) (x : Fin (m + 1) → ℝ) :=
      fredholmIntegrand K (m + 1) (fun j => B i e j (x j)) *
        ∏ j, deriv (B i e j) (x j)
    (∀ b, Integrable (F b) μ) ∧
    (∀ i e, Integrable (H i e) μ) ∧
    (∫ x, F true x ∂μ) - (∫ x, F false x ∂μ) =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ (m + 1) *
        ∑ i, ((∫ x, H i true x ∂μ) - ∫ x, H i false x ∂μ) := by
  intro μ F B H
  obtain ⟨hcont, hcoord⟩ := fredholmIntegrand_open_contour_slices (m := m) K hK hline
  obtain ⟨hi, hB, hsub⟩ := integral_contour_product_sub_of_close γ hc hsmooth
    ε hε hball hclose (fredholmIntegrand K (m + 1)) hcont hcoord
  refine ⟨fun b => ?_, hB, ?_⟩
  · change Integrable (fun x => fredholmIntegrand (contourFredholmKernel K (γ b)) (m + 1) x) μ
    simp_rw [normalized_open_contour_integrand]
    exact (hi (fun _ => b)).const_mul _
  · unfold F
    simp_rw [normalized_open_contour_integrand, integral_const_mul]
    rw [← mul_sub]
    exact congrArg (_ * ·) hsub


end

end KPZErgodicity.GridTail
