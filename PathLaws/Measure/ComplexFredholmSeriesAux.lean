module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UnitInterval

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology unitInterval BigOperators

namespace KPZErgodicity.GridTail

noncomputable section

private theorem intervalIntegrable_mul_deriv {γ : ℝ → ℂ} {f : ℂ → ℂ}
    {a b : ℝ} (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hf : ContinuousOn (f ∘ γ) (Icc a b)) :
    IntervalIntegrable (fun x => f (γ x) * deriv γ x) volume a b := by
  -- On the open piece, the ordinary tangent agrees with the continuous one-sided extension.
  have hcont := hf.mul (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
  have hi := hcont.integrableOn_compact (μ := volume) isCompact_Icc
  apply hi.congr_fun_ae
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
    change f (γ x) * derivWithin γ (Icc a b) x = f (γ x) * deriv γ x
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- The piecewise smooth tangent in BCF `TWprop1` is integrable on the
closed parameter interval. -/
theorem integrableOn_deriv_of_piecewise_contDiff (γ : ℝ → ℂ)
    (hsmooth : ∃ (m : ℕ) (a : Fin (m + 2) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (m + 1)) = 1 ∧
        ∀ i : Fin (m + 1), ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ))) :
    IntegrableOn (deriv γ) (Icc 0 1) := by
  obtain ⟨m, a, ha, h₀, h₁, hd⟩ := hsmooth
  have hp (i : Fin (m + 1)) : IntervalIntegrable (deriv γ) volume (a i.castSucc) (a i.succ) := by
    simpa only [one_mul] using
      intervalIntegrable_mul_deriv (f := fun _ => 1) (ha Fin.castSucc_lt_succ) (hd i)
        continuousOn_const
  have hi (i : Fin (m + 2)) : IntervalIntegrable (deriv γ) volume (a 0) (a i) :=
    Fin.induction (by simp) (fun i hi => hi.trans (hp i)) i
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one, ← h₀, ← h₁]
  exact hi _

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

/-- Lean's local derivation for the contour deformation cited as `TW08b`,
Proposition 1, in BCF `TWprop1`: disc primitives and straight
connectors between matching parameters prove equality of the holomorphic
integrals, with both integrals well-defined. -/
theorem integral_mul_deriv_eq_of_close_closed_contours (γ₀ γ₁ : ℝ → ℂ) {U : Set ℂ}
    (hc : ∀ γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ)), ContinuousOn γ (Icc 0 1))
    (hclosed : ∀ γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ)), γ 0 = γ 1)
    (hsmooth : ∀ γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ)), ∃ (m : ℕ) (a : Fin (m + 2) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (m + 1)) = 1 ∧
        ∀ i : Fin (m + 1), ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ)))
    (ε : ℝ) (hε : 0 < ε)
    (hball : ∀ s ∈ Icc (0 : ℝ) 1, Metric.ball (γ₀ s) (2 * ε) ⊆ U)
    (hclose : ∀ s ∈ Icc (0 : ℝ) 1, dist (γ₁ s) (γ₀ s) < ε)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) :
    (∀ γ ∈ ({γ₀, γ₁} : Set (ℝ → ℂ)),
      IntegrableOn (fun x => f (γ x) * deriv γ x) (Icc 0 1)) ∧
      (∫ x in Icc (0 : ℝ) 1, f (γ₁ x) * deriv γ₁ x) =
        ∫ x in Icc (0 : ℝ) 1, f (γ₀ x) * deriv γ₀ x := by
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
  refine ⟨hi, ?_⟩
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
  let E (s : ℝ) := ∫ x in (0 : ℝ)..1,
    f (AffineMap.lineMap (γ₀ s) (γ₁ s) x) * (γ₁ s - γ₀ s)
  have hcell (n : ℕ) :
      (∫ x in (a n : ℝ)..a (n + 1), f (γ₁ x) * deriv γ₁ x) -
        (∫ x in (a n : ℝ)..a (n + 1), f (γ₀ x) * deriv γ₀ x) =
        E (a (n + 1)) - E (a n) := by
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
        E x = F (γ₁ x) - F (γ₀ x) :=
      integral_lineMap_eq_sub (convex_ball _ _) (hV x hx).1 (hV x hx).2 hfV.continuousOn hF
    rw [hE _ ⟨hle, le_rfl⟩, hE _ ⟨le_rfl, hle⟩]
    abel
  -- The connector contributions telescope, and the two end connectors coincide.
  have htel (n : ℕ) :
      (∫ x in (0 : ℝ)..a n, f (γ₁ x) * deriv γ₁ x) -
        (∫ x in (0 : ℝ)..a n, f (γ₀ x) * deriv γ₀ x) =
        E (a n) - E 0 := by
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
  have he : E 1 = E 0 := by simp only [E, ← hclosed γ₀ h₀, ← hclosed γ₁ h₁]
  have hh := htel N
  rw [ha₁ N le_rfl, show ((1 : I) : ℝ) = 1 from rfl, he, sub_self] at hh
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hh
  exact sub_eq_zero.mp hh

private theorem ae_pi_unitInterval (m : ℕ) :
    ∀ᵐ x : Fin m → ℝ ∂(Measure.pi fun _ => volume.restrict (Icc 0 1)), ∀ i, x i ∈ Icc 0 1 :=
  eventually_all.mpr fun _ =>
    Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)

/-- The tangent-weighted product integral in BCF `TWprop1` is integrable
when the coefficient is continuous on the product of the contour images. -/
theorem integrable_contour_product {m : ℕ} (γ : Fin m → ℝ → ℂ) {U : Set ℂ}
    (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hγ : ∀ i, MapsTo (γ i) (Icc 0 1) U)
    (hd : ∀ i, IntegrableOn (deriv (γ i)) (Icc 0 1))
    (F : (Fin m → ℂ) → ℂ) (hF : ContinuousOn F (univ.pi fun _ => U)) :
    Integrable (fun x : Fin m → ℝ => F (fun i => γ i (x i)) * ∏ i, deriv (γ i) (x i))
      (Measure.pi fun _ => volume.restrict (Icc 0 1)) := by
  let C : Set (Fin m → ℝ) := univ.pi fun _ => Icc 0 1
  have hm : ContinuousOn (fun x : Fin m → ℝ => F (fun i => γ i (x i))) C := by
    apply hF.comp
    · exact continuousOn_pi.mpr fun i => (hc i).comp (continuous_apply i).continuousOn
        (fun x hx => mem_univ_pi.mp hx i)
    · exact fun x hx => mem_univ_pi.mpr fun i => hγ i (mem_univ_pi.mp hx i)
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).exists_bound_of_continuousOn hm
  apply (Integrable.fintype_prod hd).bdd_mul
  · rw [← Measure.restrict_pi_pi]
    exact hm.aestronglyMeasurable (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  · exact (ae_pi_unitInterval m).mono fun x hx => hM x (mem_univ_pi.mpr hx)

/-- Lean's coefficientwise derivation for the contour deformation cited as
`TW08b`, Proposition 1, in BCF `TWprop1`. Joint analyticity on the product
`U^m` implies separate differentiability in each coordinate; integrability
and Fubini then replace one closed contour at a time. -/
theorem integral_contour_product_eq {m : ℕ} (γ : Bool → ℝ → ℂ) {U : Set ℂ}
    (hc : ∀ b, ContinuousOn (γ b) (Icc 0 1))
    (hγ : ∀ b, MapsTo (γ b) (Icc 0 1) U)
    (hd : ∀ b, IntegrableOn (deriv (γ b)) (Icc 0 1))
    (hline : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      (∫ x in Icc (0 : ℝ) 1, f (γ true x) * deriv (γ true) x) =
        ∫ x in Icc (0 : ℝ) 1, f (γ false x) * deriv (γ false) x)
    (F : (Fin m → ℂ) → ℂ) (hF : AnalyticOnNhd ℂ F (univ.pi fun _ => U)) :
    let μ := Measure.pi (fun _ : Fin m => volume.restrict (Icc 0 1))
    let G := fun (s : Fin m → Bool) (x : Fin m → ℝ) =>
      F (fun i => γ (s i) (x i)) * ∏ i, deriv (γ (s i)) (x i)
    (∀ s, Integrable (G s) μ) ∧
      (∫ x, G (fun _ => true) x ∂μ) = ∫ x, G (fun _ => false) x ∂μ := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let G := fun (s : Fin m → Bool) (x : Fin m → ℝ) =>
    F (fun i => γ (s i) (x i)) * ∏ i, deriv (γ (s i)) (x i)
  have hi (s : Fin m → Bool) : Integrable (G s) (Measure.pi fun _ => μ) :=
    integrable_contour_product (fun i => γ (s i)) (fun i => hc (s i)) (fun i => hγ (s i))
      (fun i => hd (s i)) F hF.continuousOn
  refine ⟨hi, ?_⟩
  change (∫ x, G (fun _ => true) x ∂(Measure.pi fun _ => μ)) =
    ∫ x, G (fun _ => false) x ∂(Measure.pi fun _ => μ)
  have hreplace (s : Fin m → Bool) (i : Fin m) :
      (∫ x, G (Function.update s i true) x ∂(Measure.pi fun _ => μ)) =
        ∫ x, G (Function.update s i false) x ∂(Measure.pi fun _ => μ) := by
    cases m with
    | zero => exact i.elim0
    | succ n =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
      have he : MeasurePreserving e.symm
          (μ.prod (Measure.pi fun _ : Fin n => μ)) (Measure.pi fun _ : Fin (n+1) => μ) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm e
      have hfub (b : Bool) :
          (∫ x, G (Function.update s i b) x ∂(Measure.pi fun _ => μ)) =
            ∫ w : Fin n → ℝ, ∫ x, G (Function.update s i b) (i.insertNth (α := fun _ => ℝ) x w) ∂μ
              ∂(Measure.pi fun _ => μ) := by
        calc
          _ = ∫ p, (G (Function.update s i b) ∘ e.symm) p
              ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := (he.integral_comp' _).symm
          _ = _ := integral_prod_symm _ (he.integrable_comp_of_integrable (hi _))
      rw [hfub true, hfub false]
      apply integral_congr_ae
      filter_upwards [ae_pi_unitInterval n] with w hw
      let z (j : Fin n) := γ (s (i.succAbove j)) (w j)
      let f (v : ℂ) := F (i.insertNth v z)
      have hf : DifferentiableOn ℂ f U := by
        intro v hv
        have hz : i.insertNth v z ∈ univ.pi (fun _ => U) := by
          apply mem_univ_pi.mpr
          rw [i.forall_iff_succAbove]
          refine ⟨?_, fun j => ?_⟩
          · simpa only [Fin.insertNth_apply_same] using hv
          · simpa only [Fin.insertNth_apply_succAbove] using hγ _ (hw j)
        have ha : AnalyticAt ℂ (fun v => i.insertNth (α := fun _ => ℂ) v z) v := by
          apply AnalyticAt.pi
          rw [i.forall_iff_succAbove]
          exact ⟨analyticAt_id.congr (Eventually.of_forall fun x =>
              (Fin.insertNth_apply_same (α := fun _ => ℂ) i x z).symm),
            fun j => by simpa only [Fin.insertNth_apply_succAbove] using
              (analyticAt_const (𝕜 := ℂ) (x := v) (v := z j))⟩
        exact ((hF _ hz).comp (f := fun v => i.insertNth (α := fun _ => ℂ) v z) ha).differentiableAt.differentiableWithinAt
      have hsplit (b : Bool) (x : ℝ) :
          G (Function.update s i b) (i.insertNth (α := fun _ => ℝ) x w) =
            (∏ j : Fin n, deriv (γ (s (i.succAbove j))) (w j)) *
              (f (γ b x) * deriv (γ b) x) := by
        have harg :
            (fun j => γ (Function.update s i b j) (i.insertNth (α := fun _ => ℝ) x w j)) =
              i.insertNth (α := fun _ => ℂ) (γ b x) z := by
          ext j
          revert j
          rw [i.forall_iff_succAbove]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.update_self,
            Function.update_of_ne (Fin.succAbove_ne _ _), z]
          exact ⟨trivial, fun _ => trivial⟩
        change F _ * (∏ j, deriv (γ (Function.update s i b j)) (i.insertNth (α := fun _ => ℝ) x w j)) = _
        rw [harg, i.prod_univ_succAbove]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.update_self,
          Function.update_of_ne (Fin.succAbove_ne _ _), f]
        ring
      simp_rw [hsplit, integral_const_mul]
      exact congrArg (_ * ·) (hline f hf)
  -- Replace the finitely many coordinates by induction on the set already changed.
  have hsets (t : Finset (Fin m)) :
      (∫ x, G (fun i => decide (i ∈ t)) x ∂(Measure.pi fun _ => μ)) =
        ∫ x, G (fun _ => false) x ∂(Measure.pi fun _ => μ) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hit ih =>
      have hf : Function.update (fun j => decide (j ∈ t)) i false =
          (fun j => decide (j ∈ t)) := by
        ext j
        by_cases hj : j = i
        · simp [hj, hit]
        · simp [Function.update_of_ne hj]
      have ht : Function.update (fun j => decide (j ∈ t)) i true =
          (fun j => decide (j ∈ insert i t)) := by
        ext j
        by_cases hj : j = i
        · simp [hj]
        · simp [Finset.mem_insert, hj]
      rw [← ht, hreplace, hf, ih]
  simpa only [Finset.mem_univ, decide_true] using hsets Finset.univ

end

end KPZErgodicity.GridTail
