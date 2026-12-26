module

public import PathLaws.Whittaker.GustafsonAux
public import PathLaws.Whittaker.GustafsonPeriodic
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open Complex Filter MeasureTheory Set MeasureTheory.Measure
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology

namespace PathLaws.Whittaker

noncomputable section

open GustafsonAux

private def pinchingParameters (n : ℕ) (t : ℝ) : Fin (n + 1) → ℂ :=
  Fin.cons (t : ℂ) (fun _ => 1)

private theorem pinchingParameters_pos {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∀ i, 0 < (pinchingParameters n t i).re := by
  intro i
  refine Fin.cases ?_ (fun _ => ?_) i
  · simpa [pinchingParameters] using ht
  · simp [pinchingParameters]

private theorem numerator_pinching {n m : ℕ} (t : ℝ) (w : Fin m → ℝ) :
    gustafsonNumerator (pinchingParameters n t) (pinchingParameters n t) w =
      ∏ i, gammaPair t (w i) * gammaPair 1 (w i)^n := by
  unfold gustafsonNumerator
  apply Finset.prod_congr rfl
  intro i _
  simp only [pinchingParameters, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, gammaPair, ofReal_one, mul_pow]
  ring

private def smallest {n : ℕ} (i : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  {w | ∀ j, j ≠ i → |w i| < |w j|}

private theorem measurableSet_smallest {n : ℕ} (i : Fin (n + 1)) :
    MeasurableSet (smallest i) := by
  have he : smallest i = ⋂ j, ⋂ (_ : j ≠ i), {w : Fin (n + 1) → ℝ | |w i| < |w j|} := by
    ext w
    simp only [smallest, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (by fun_prop) (by fun_prop)

private theorem ae_distinct_abs (n : ℕ) :
    ∀ᵐ w : Fin (n + 1) → ℝ, Function.Injective (fun i => |w i|) := by
  suffices h : ∀ᵐ w : Fin (n + 1) → ℝ, ∀ i j, i ≠ j → |w i| ≠ |w j| by
    exact h.mono fun _ hw _ _ he => by by_contra hn; exact hw _ _ hn he
  simp only [ae_all_iff]
  intro i j hij
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hpair :
      ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(volume.prod volume), |p.1| ≠ |p.2 k| := by
    have hs : MeasurableSet {p : ℝ × (Fin n → ℝ) | |p.1| ≠ |p.2 k|} :=
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    rw [ae_prod_iff_ae_ae hs, ae_ae_comm hs]
    refine ae_of_all _ fun v => ?_
    filter_upwards [(volume : Measure ℝ).ae_ne (v k), (volume : Measure ℝ).ae_ne (-(v k))]
      with x hx hxneg habs
    have hsq := (sq_eq_sq_iff_abs_eq_abs x (v k)).2 habs
    have he : (x - v k) * (x + v k) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp he with he | he
    · exact hx (sub_eq_zero.mp he)
    · exact hxneg (eq_neg_of_add_eq_zero_left he)
  have ht : MeasurableSet {w : Fin (n + 1) → ℝ | |w i| ≠ |w (i.succAbove k)|} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  -- Transport the two forbidden singleton values back to the full spectral space.
  rw [← hm.map_eq, ae_map_iff hm.measurable.aemeasurable ht]
  change ∀ᵐ p : ℝ × (Fin n → ℝ) ∂volume.prod volume,
    |@Fin.insertNth n (fun _ => ℝ) i p.1 p.2 i| ≠
      |@Fin.insertNth n (fun _ => ℝ) i p.1 p.2 (i.succAbove k)|
  simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hpair

private theorem integral_smallest {n : ℕ} {f : TodaState n → ℂ}
    (hf : Integrable f (sklyaninMeasure n))
    (hsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) w, f (fun i => w (σ i)) = f w) :
    Integrable ((smallest 0).indicator f) (sklyaninMeasure n) ∧
      (∫ w, f w ∂sklyaninMeasure n) =
        (n + 1 : ℂ) * ∫ w, (smallest 0).indicator f w ∂sklyaninMeasure n := by
  classical
  have hi (i : Fin (n + 1)) := hf.indicator (measurableSet_smallest i)
  refine ⟨hi 0, ?_⟩
  have hpartition : (fun w => ∑ i, (smallest i).indicator f w) =ᵐ[sklyaninMeasure n] f := by
    change _ =ᵐ[volume.withDensity _] _
    filter_upwards [(withDensity_absolutelyContinuous volume _).ae_le (ae_distinct_abs n)] with w hw
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => |w i|) Finset.univ_nonempty
    have hwi : w ∈ smallest i := fun j hji =>
      (hmin j (Finset.mem_univ j)).lt_of_ne (fun he => hji (hw he).symm)
    rw [Finset.sum_eq_single i, Set.indicator_of_mem hwi]
    · intro j _ hji
      apply Set.indicator_of_notMem
      intro hwj
      exact (not_lt_of_ge (hmin j (Finset.mem_univ j))) (hwj i hji.symm)
    · intro hi'
      exact (hi' (Finset.mem_univ i)).elim
  have he (i : Fin (n + 1)) :
      (∫ w, (smallest i).indicator f w ∂sklyaninMeasure n) =
        ∫ w, (smallest 0).indicator f w ∂sklyaninMeasure n := by
    let σ := Equiv.swap i 0
    let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ).symm
    have hew (w : TodaState n) (j : Fin (n + 1)) : e w j = w (σ j) :=
      Equiv.piCongrLeft_symm_apply _ _ _ _
    have hpres : MeasurePreserving e (sklyaninMeasure n) (sklyaninMeasure n) := by
      rw [show (e : TodaState n → TodaState n) = fun w j => w (σ j) from
        funext fun w => funext (hew w)]
      exact (sklyanin_measure_properties n).2.2.2 σ
    have hr (w : TodaState n) : e w ∈ smallest i ↔ w ∈ smallest 0 := by
      simp only [smallest, mem_ofPred_eq, hew]
      have hσ : σ i = 0 := Equiv.swap_apply_left _ _
      rw [hσ]
      constructor
      · intro h j hj
        have hk : σ.symm j ≠ i := fun hh => hj (by rw [← hσ, ← hh, σ.apply_symm_apply])
        simpa only [σ.apply_symm_apply] using h (σ.symm j) hk
      · intro h j hj
        exact h (σ j) (fun hh => hj (σ.injective (hh.trans hσ.symm)))
    rw [← hpres.integral_comp' ((smallest i).indicator f)]
    apply integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ smallest 0
    · exact (Set.indicator_of_mem (hr w |>.2 hw) _).trans
        ((congrArg f (funext (hew w))).trans
          ((hsym σ w).trans (Set.indicator_of_mem hw _).symm))
    · rw [Set.indicator_of_notMem (fun h => hw ((hr w).1 h)), Set.indicator_of_notMem hw]
  rw [← integral_congr_ae hpartition, integral_finsetSum _ (fun i _ => hi i)]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]

private def measureDenominator (n : ℕ) : ℝ := n.factorial * (2 * Real.pi)^n

private theorem measureDenominator_pos (n : ℕ) : 0 < measureDenominator n := by
  unfold measureDenominator
  positivity

private theorem transfer_density {n : ℕ} {f : TodaState n → ℂ}
    (hf : Integrable f (sklyaninMeasure n)) :
    Integrable (fun w => (rho w : ℂ) * f w) ∧
      (∫ w, f w ∂sklyaninMeasure n) =
        (measureDenominator (n + 1) : ℂ)⁻¹ * ∫ w, (rho w : ℂ) * f w := by
  have hm : Measurable fun w : TodaState n => ENNReal.ofReal (sklyaninDensity n w).re := by
    simp only [sklyanin_density_pair, ofReal_re, rho]
    fun_prop
  have hfin := ae_of_all (volume : Measure (TodaState n))
    (fun w => ENNReal.ofReal_lt_top (r := (sklyaninDensity n w).re))
  have hd (w : TodaState n) : (ENNReal.ofReal (sklyaninDensity n w).re).toReal =
      rho w / measureDenominator (n + 1) := by
    rw [sklyanin_density_pair, ofReal_re]
    apply ENNReal.toReal_ofReal
    apply div_nonneg _ (measureDenominator_pos _).le
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => gap_nonneg (w j - w i)
  have he (w : TodaState n) :
      (ENNReal.ofReal (sklyaninDensity n w).re).toReal • f w =
        (measureDenominator (n + 1) : ℂ)⁻¹ * ((rho w : ℂ) * f w) := by
    rw [hd, Complex.real_smul, ofReal_div, div_eq_mul_inv]
    ring
  have hden := ofReal_ne_zero.mpr (measureDenominator_pos (n + 1)).ne'
  -- Transfer both absolute integrability and the integral to Lebesgue measure.
  unfold sklyaninMeasure at hf ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm hfin] at hf
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
  simp_rw [he] at hf ⊢
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hden)) _).1 hf,
    integral_const_mul _ _⟩

private theorem rho_cons {n : ℕ} (x : ℝ) (v : Fin n → ℝ) :
    rho (Fin.cons x v) = rho v * ∏ i, gap (v i - x) := by
  unfold rho
  rw [Fin.prod_univ_succ]
  simp only [Finset.prod_filter, Fin.cons_zero, gap]
  have h0 :
      (∏ k : Fin (n + 1), if (0 : Fin (n + 1)) < k then
        ((Fin.cons x v : Fin (n + 1) → ℝ) k - x) * Real.sinh (Real.pi * ((Fin.cons x v : Fin (n + 1) → ℝ) k - x)) / Real.pi else 1) =
        ∏ i, (v i - x) * Real.sinh (Real.pi * (v i - x)) / Real.pi := by
    rw [Fin.prod_univ_succ]
    simp [Fin.pos_iff_ne_zero]
  rw [h0, mul_comm]
  apply congrArg (fun a : ℝ => a * _)
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ]
  simp [Fin.succ_lt_succ_iff]

private def rescaledRegion {n : ℕ} (t : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | ∀ i, |t * p.1| < |p.2 i|}

private theorem measurableSet_rescaledRegion {n : ℕ} (t : ℝ) :
    MeasurableSet (rescaledRegion (n := n) t) := by
  have he : rescaledRegion t = ⋂ i, {p : ℝ × (Fin n → ℝ) | |t * p.1| < |p.2 i|} := by
    ext p
    simp only [rescaledRegion, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)

private theorem cons_mem_smallest {n : ℕ} {x : ℝ} {v : Fin n → ℝ} :
    Fin.cons x v ∈ smallest 0 ↔ ∀ i, |x| < |v i| := by
  constructor
  · intro h i
    exact h i.succ (Fin.succ_ne_zero _)
  · intro h j
    exact Fin.cases (fun hne => (hne rfl).elim) (fun i _ => h i) j

private theorem rescaled_measurable {n : ℕ} {t : ℝ} (ht : 0 < t) :
    AEStronglyMeasurable ((rescaledRegion t).indicator
      (fun p : ℝ × (Fin n → ℝ) => rescaledKernel t p.1 p.2)) volume := by
  have hcont (s : ℝ) (hs : 0 < s) : Continuous (gammaPair s) :=
    continuous_iff_continuousAt.2 fun x =>
      (gammaPair_continuousAt (t := s) (x := x) (Or.inl hs)).comp (by fun_prop)
  have hg : Continuous gap := by unfold gap; fun_prop
  have hr : Continuous (fun v : Fin n → ℝ => rho v) := by unfold rho; fun_prop
  have hc : Continuous (fun u : ℝ => (1 + u^2)⁻¹) :=
    (by fun_prop : Continuous (fun u : ℝ => 1 + u^2)).inv₀ (fun _ => by positivity)
  have hpos : 0 < 1 + t := by positivity
  have hone := hcont 1 zero_lt_one
  have hx : Continuous (fun p : ℝ × (Fin n → ℝ) => t * p.1) := by fun_prop
  have hrow : Continuous (fun p : ℝ × (Fin n → ℝ) =>
      ∏ i, (gap (p.2 i - t * p.1) : ℂ) * gammaPair t (p.2 i) * gammaPair 1 (p.2 i)^(n+1)) := by
    fun_prop
  have hc' := Complex.continuous_ofReal.comp (hc.comp (continuous_fst (X := ℝ) (Y := Fin n → ℝ)))
  have hK : Continuous (fun p : ℝ × (Fin n → ℝ) => rescaledKernel t p.1 p.2) :=
    (((hc'.mul ((hcont _ hpos).comp hx)).mul (((hcont 1 zero_lt_one).comp hx).pow _)).mul
      (Complex.continuous_ofReal.comp (hr.comp continuous_snd))).mul hrow
  exact hK.aestronglyMeasurable.indicator (measurableSet_rescaledRegion t)

private theorem rescaled_integrable {n : ℕ} {t : ℝ} (ht : 0 < t) (hT : t ≤ 1) :
    Integrable ((rescaledRegion t).indicator
      (fun p : ℝ × (Fin n → ℝ) => rescaledKernel t p.1 p.2)) := by
  obtain ⟨M, hM, hi, hb⟩ := rescaledKernel_bound n
  refine hi.mono' (rescaled_measurable ht) (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ rescaledRegion t
  · rw [Set.indicator_of_mem hp]
    exact hb t p.1 p.2 ht hT (fun i => (hp i).le)
  · rw [Set.indicator_of_notMem hp, norm_zero]
    positivity

private theorem scaled_integral {n : ℕ} {t : ℝ} (ht : 0 < t) (hT : t ≤ 1) :
    let f : TodaState n → ℂ := gustafsonNumerator (pinchingParameters (n+1) t) (pinchingParameters (n+1) t)
    Integrable f (sklyaninMeasure n) ∧
      Integrable ((rescaledRegion t).indicator (fun p : ℝ × (Fin n → ℝ) =>
        rescaledKernel t p.1 p.2)) ∧
      ((2 * t : ℝ) : ℂ) * (∫ w, f w ∂sklyaninMeasure n) =
        (2 * (n + 1) / (measureDenominator (n+1) : ℂ)) *
          ∫ p : ℝ × (Fin n → ℝ),
            (rescaledRegion t).indicator (fun q => rescaledKernel t q.1 q.2) p := by
  dsimp only
  let f : TodaState n → ℂ := gustafsonNumerator (pinchingParameters (n+1) t) (pinchingParameters (n+1) t)
  have hf := (gustafson_shift n _ _ (pinchingParameters_pos ht) (pinchingParameters_pos ht)).1
  change Integrable f (sklyaninMeasure n) ∧ _
  refine ⟨hf, rescaled_integrable ht hT, ?_⟩
  -- The regions agree in measure under the permutations that move the distinguished coordinate.
  have hp := integral_smallest hf (fun σ _ => Finset.prod_equiv σ (by simp) (fun _ _ => rfl))
  obtain ⟨hi, hI⟩ := transfer_density hp.1
  let F (p : ℝ × (Fin n → ℝ)) :=
    (rho (Fin.cons p.1 p.2) : ℂ) * (smallest 0).indicator f (Fin.cons p.1 p.2)
  let R := (rescaledRegion t).indicator (fun p : ℝ × (Fin n → ℝ) => rescaledKernel t p.1 p.2)
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hcons (p : ℝ × (Fin n → ℝ)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p =
        Fin.cons p.1 p.2 := Fin.insertNth_zero' _ _
  have hF : Integrable F := by
    simpa only [Function.comp_def, hcons, F] using he.integrable_comp_of_integrable hi
  have hIF : (∫ w, (rho w : ℂ) * (smallest 0).indicator f w) = ∫ p, F p := by
    simpa only [hcons, F] using (he.integral_comp' (fun w => (rho w : ℂ) *
      (smallest 0).indicator f w)).symm
  -- Scaling the first coordinate contributes one factor of t. The second
  -- factor belongs to the residue limit and is moved into the Gamma pair.
  have hscale (u : ℝ) (v : Fin n → ℝ) :
      R (u, v) = ((t^2 : ℝ) : ℂ) * F (t * u, v) := by
    have hm : (u, v) ∈ rescaledRegion t ↔ Fin.cons (t*u) v ∈ smallest 0 :=
      cons_mem_smallest.symm
    by_cases hmem : (u, v) ∈ rescaledRegion t
    · simp only [R, Set.indicator_of_mem hmem, F, Set.indicator_of_mem (hm.1 hmem),
        rho_cons, f, numerator_pinching, ofReal_mul, ofReal_prod, rescaledKernel]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [show (↑(t^2) : ℂ) * ((↑(rho v) * (∏ i, (gap (v i - t * u) : ℂ))) *
          (gammaPair t (t * u) * gammaPair 1 (t * u)^(n+1) *
            ∏ i, gammaPair t (v i) * gammaPair 1 (v i)^(n+1))) =
          ((↑(t^2) : ℂ) * gammaPair t (t * u)) * gammaPair 1 (t * u)^(n+1) * ↑(rho v) *
            ((∏ i, (gap (v i - t * u) : ℂ)) *
              ∏ i, gammaPair t (v i) * gammaPair 1 (v i)^(n+1)) by ring,
        rescale_pair t u ht, ← Finset.prod_mul_distrib]
      simp only [mul_assoc]
      ring
    · simp only [R, F, Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem (fun h => hmem (hm.2 h)), mul_zero]
  have hR : Integrable R := rescaled_integrable ht hT
  have hIR : (∫ p, R p) = (t : ℂ) * ∫ p, F p := by
    rw [Measure.volume_eq_prod] at hR hF ⊢
    rw [integral_prod_symm _ hR, integral_prod_symm _ hF, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun v => ?_)
    simp_rw [hscale]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => F (x, v)) t,
      abs_of_pos (inv_pos.mpr ht), Complex.real_smul, ofReal_inv, ofReal_pow]
    field_simp [ofReal_ne_zero.mpr ht.ne']
  change ((2 * t : ℝ) : ℂ) * (∫ w, f w ∂sklyaninMeasure n) = _ * ∫ p, R p
  rw [hp.2, hI, hIF, hIR, ofReal_mul, ofReal_ofNat]
  ring

private def lowerKernel {n : ℕ} (v : Fin n → ℝ) : ℂ :=
  (rho v : ℂ) * ∏ i, gammaPair 1 (v i)^(n+1)

private theorem lowerKernel_succ (n : ℕ) (v : Fin (n + 1) → ℝ) :
    lowerKernel v = (rho v : ℂ) *
      gustafsonNumerator (fun _ : Fin (n+2) => 1) (fun _ : Fin (n+2) => 1) v := by
  simp only [lowerKernel, gustafsonNumerator, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, gammaPair, ofReal_one, mul_pow]

private theorem lowerKernel_integrable (n : ℕ) :
    Integrable (lowerKernel : (Fin n → ℝ) → ℂ) := by
  cases n with
  | zero =>
    simp [Measure.volume_pi_eq_dirac (fun _ : Fin 0 => (0 : ℝ))]
  | succ n =>
    change Integrable (fun v : Fin (n + 1) → ℝ => lowerKernel v)
    simp_rw [lowerKernel_succ]
    exact (transfer_density (gustafson_shift n (fun _ => 1) (fun _ => 1)
      (fun _ => by simp) (fun _ => by simp)).1).1

private theorem ae_nonzero_coordinates (n : ℕ) :
    ∀ᵐ p : ℝ × (Fin n → ℝ), ∀ i, p.2 i ≠ 0 := by
  have hv : ∀ᵐ v : Fin n → ℝ, ∀ i, v i ≠ 0 := by
    simp only [ae_all_iff]
    intro i
    exact (quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) i).ae
      ((volume : Measure ℝ).ae_ne 0)
  rw [Measure.volume_eq_prod]
  exact quasiMeasurePreserving_snd.ae hv

private theorem rescaled_limit (n : ℕ) :
    Integrable (lowerKernel : (Fin n → ℝ) → ℂ) ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, Integrable ((rescaledRegion t).indicator
        (fun p : ℝ × (Fin n → ℝ) => rescaledKernel t p.1 p.2))) ∧
      Tendsto (fun t : ℝ => ∫ p : ℝ × (Fin n → ℝ),
      (rescaledRegion t).indicator (fun q => rescaledKernel t q.1 q.2) p)
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * ∫ v : Fin n → ℝ, lowerKernel v)) := by
  -- Dominated convergence on the rescaled region uses the Cauchy factor
  -- in the first coordinate and exponential decay in the lower-rank variables.
  obtain ⟨M, hM, hi, hb⟩ := rescaledKernel_bound n
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hT : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    nhdsWithin_le_nhds (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  refine ⟨lowerKernel_integrable n, (ht.and hT).mono (fun t h =>
    rescaled_integrable h.1 h.2), ?_⟩
  have hlim : Tendsto (fun t : ℝ => ∫ p : ℝ × (Fin n → ℝ),
        (rescaledRegion t).indicator (fun q => rescaledKernel t q.1 q.2) p) (𝓝[>] 0)
      (𝓝 (∫ p : ℝ × (Fin n → ℝ), (((1 + p.1^2)⁻¹ : ℝ) : ℂ) * lowerKernel p.2)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact ht.mono fun t ht' => rescaled_measurable ht'
    · filter_upwards [ht, hT] with t ht' hT'
      refine ae_of_all _ fun p => ?_
      by_cases hp : p ∈ rescaledRegion t
      · rw [Set.indicator_of_mem hp]
        exact hb t p.1 p.2 ht' hT' fun i => (hp i).le
      · rw [Set.indicator_of_notMem hp, norm_zero]
        positivity
    · filter_upwards [ae_nonzero_coordinates n] with p hv
      let u := p.1
      let v := p.2
      have hx : Tendsto (fun t : ℝ => t * u) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using (show ContinuousAt (fun t : ℝ => t * u) 0 by fun_prop).tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), p ∈ rescaledRegion t := by
        change ∀ᶠ t in _, ∀ i, |t * u| < |v i|
        rw [Filter.eventually_all]
        intro i
        have ha : Tendsto (fun t => |t * u|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [abs_zero] using hx.abs
        exact ha.eventually_lt tendsto_const_nhds (abs_pos.mpr (hv i))
      refine Tendsto.congr' (hnear.mono fun t hp => (Set.indicator_of_mem hp _).symm) ?_
      have hshift : Tendsto (fun t : ℝ => gammaPair (1 + t) (t * u)) (𝓝[>] 0) (𝓝 1) := by
        have hc := (gammaPair_continuousAt (t := 1) (x := 0) (Or.inl zero_lt_one)).tendsto
        have hs : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝 1) := by
          simpa only [add_zero, id_eq] using tendsto_const_nhds.add
            (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
        simpa only [Function.comp_def, gammaPair, ofReal_one, ofReal_zero, mul_zero, add_zero,
          sub_zero, Gamma_one, one_mul] using hc.comp (hs.prodMk_nhds hx)
      have hhead : Tendsto (fun t : ℝ => gammaPair 1 (t * u)) (𝓝[>] 0) (𝓝 1) := by
        have hc := (gammaPair_continuousAt (t := 1) (x := 0) (Or.inl zero_lt_one)).tendsto
        simpa only [Function.comp_def, gammaPair, ofReal_one, ofReal_zero, mul_zero, add_zero,
          sub_zero, Gamma_one, one_mul] using
          hc.comp (tendsto_const_nhds.prodMk_nhds hx)
      have hcoup (i : Fin n) :
          Tendsto (fun t : ℝ => (gap (v i - t * u) : ℂ) * gammaPair t (v i))
            (𝓝[>] 0) (𝓝 1) := by
        have hg : Continuous (fun x => (gap x : ℂ)) := by unfold gap; fun_prop
        have hg' := hg.continuousAt.tendsto.comp ((tendsto_const_nhds (x := v i)).sub hx)
        have hgp := (gammaPair_continuousAt (t := 0) (x := v i) (Or.inr (hv i))).tendsto.comp
          ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).prodMk_nhds
            tendsto_const_nhds)
        have hvi : v i ≠ 0 := hv i
        have hl : Tendsto (fun t : ℝ => (gap (v i - t * u) : ℂ) * gammaPair t (v i))
            (𝓝[>] 0) (𝓝 ((gap (v i) : ℂ) * gammaPair 0 (v i))) := by
          simpa only [sub_zero, Function.comp_def, id_eq] using hg'.mul hgp
        rwa [gap_mul_gammaPair_zero hvi] at hl
      have hrows : Tendsto (fun t : ℝ => ∏ i, (gap (v i - t * u) : ℂ) *
          gammaPair t (v i) * gammaPair 1 (v i)^(n+1)) (𝓝[>] 0)
          (𝓝 (∏ i, gammaPair 1 (v i)^(n+1))) := by
        simpa only [one_mul] using tendsto_finsetProd Finset.univ
          (fun i _ => (hcoup i).mul (tendsto_const_nhds (x := gammaPair 1 (v i)^(n+1))))
      simpa only [rescaledKernel, lowerKernel, one_pow, mul_one, mul_assoc] using
        ((((tendsto_const_nhds (x := (((1 + u^2)⁻¹ : ℝ) : ℂ))).mul hshift).mul
          (hhead.pow (n+1))).mul (tendsto_const_nhds (x := (rho v : ℂ)))).mul hrows
  have he : (∫ p : ℝ × (Fin n → ℝ), (((1 + p.1^2)⁻¹ : ℝ) : ℂ) * lowerKernel p.2) =
      (Real.pi : ℂ) * ∫ v : Fin n → ℝ, lowerKernel v := by
    rw [Measure.volume_eq_prod, integral_prod_mul (fun u : ℝ => (((1 + u^2)⁻¹ : ℝ) : ℂ))
      (fun v : Fin n → ℝ => lowerKernel v), integral_complex_ofReal, integral_univ_inv_one_add_sq]
  rwa [he] at hlim

private theorem scaled_limit (n : ℕ) :
    Integrable (lowerKernel : (Fin n → ℝ) → ℂ) ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (gustafsonNumerator
        (pinchingParameters (n+1) t) (pinchingParameters (n+1) t)) (sklyaninMeasure n)) ∧
      Tendsto (fun t : ℝ => ((2 * t : ℝ) : ℂ) *
      ∫ w, gustafsonNumerator (pinchingParameters (n+1) t) (pinchingParameters (n+1) t) w
        ∂sklyaninMeasure n) (𝓝[>] 0)
      (𝓝 ((measureDenominator n : ℂ)⁻¹ * ∫ v : Fin n → ℝ, lowerKernel v)) := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hT : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    nhdsWithin_le_nhds (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨hlo, _, hlim⟩ := rescaled_limit n
  refine ⟨hlo, ht.mono (fun t ht' =>
    (gustafson_shift n _ _ (pinchingParameters_pos ht') (pinchingParameters_pos ht')).1), ?_⟩
  have hlim := hlim.const_mul (2 * (n + 1) / (measureDenominator (n+1) : ℂ))
  -- The number of regions supplies the factorial ratio. The Cauchy integral
  -- and the factor two supply the remaining factor of 2π.
  have hnormal : 2 * (n + 1) / (measureDenominator (n+1) : ℂ) * (Real.pi : ℂ) =
      (measureDenominator n : ℂ)⁻¹ := by
    simp only [measureDenominator, Nat.factorial_succ, pow_succ, ofReal_mul, ofReal_natCast,
      Nat.cast_mul, Nat.cast_succ, ofReal_add, ofReal_one, ofReal_pow, ofReal_ofNat]
    have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [← mul_assoc, hnormal] at hlim
  exact hlim.congr' (by
    filter_upwards [ht, hT] with t ht' hT'
    exact (scaled_integral ht' hT' (n := n)).2.2.symm)

private theorem gamma_two : Gamma (2 : ℂ) = 1 := by
  convert Gamma_nat_eq_factorial 1 using 1 <;> norm_num

private theorem value_constant_one (n : ℕ) :
    gustafsonValue (fun _ : Fin (n + 1) => 1) (fun _ => 1) =
      (Gamma (2 * (n + 1 : ℂ)))⁻¹ := by
  simp only [gustafsonValue, one_add_one_eq_two, gamma_two, Finset.prod_const, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, one_div]
  rw [mul_comm]

private theorem scaled_value_limit (n : ℕ) :
    Tendsto (fun t : ℝ => ((2 * t : ℝ) : ℂ) *
      gustafsonValue (pinchingParameters (n+1) t) (pinchingParameters (n+1) t))
      (𝓝[>] 0) (𝓝 ((Gamma (2 * (n + 1 : ℂ)))⁻¹)) := by
  let z : ℂ := 2 * (n + 1 : ℂ)
  have hz : 0 < z.re := by
    dsimp [z]
    rw [show (2 : ℂ) = (2 : ℝ) by norm_num, re_ofReal_mul, add_re, natCast_re, one_re]
    positivity
  have gammaCont (w : ℂ) (hw : 0 < w.re) : ContinuousAt Gamma w := by
    apply continuousAt_Gamma
    intro k hk
    rw [hk, neg_re, natCast_re] at hw
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg k))) hw
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  -- The pole of Gamma at 2t is canceled by recurrence before the limit.
  have he (t : ℝ) (ht' : 0 < t) :
      ((2 * t : ℝ) : ℂ) *
        gustafsonValue (pinchingParameters (n+1) t) (pinchingParameters (n+1) t) =
        Gamma (1 + 2 * t) * Gamma (1 + t)^(2*(n+1)) / Gamma (z + 2 * t) := by
    have h2t : (2 : ℂ) * (t : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ht'.ne')
    unfold gustafsonValue pinchingParameters
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
    simp only [one_add_one_eq_two, gamma_two, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_pow, mul_one, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [show (t : ℂ) + t = 2 * t by ring, ofReal_mul, ofReal_ofNat,
      show 1 + (2 : ℂ) * t = 2 * t + 1 by ring, Gamma_add_one _ h2t,
      show 2 * (t : ℂ) + (↑n + 1) * 2 = z + 2 * t by dsimp [z]; ring,
      add_comm (t : ℂ) 1, mul_comm 2 (n + 1), pow_mul, pow_two]
    ring
  have ha (a b : ℂ) : Tendsto (fun t : ℝ => a + b * (t : ℂ)) (𝓝[>] 0) (𝓝 a) := by
    have h : Continuous (fun t : ℝ => a + b * (t : ℂ)) := by fun_prop
    simpa only [ofReal_zero, mul_zero, add_zero] using
      (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have h1 := (gammaCont 1 (by simp)).tendsto
  have h2 := (gammaCont z hz).tendsto
  refine Tendsto.congr' (ht.mono fun t ht' => (he t ht').symm) ?_
  simpa only [Function.comp_def, Pi.div_def, one_mul, Gamma_one, one_pow, one_div, z] using
    ((h1.comp (ha 1 2)).mul ((h1.comp (ha 1 1)).pow (2*(n+1)))).div
      (h2.comp (ha z 2)) (Gamma_ne_zero_of_re_pos hz)

/-- Gustafson Thm. 5.1, Kozlowski's `ecriture integrale Gustafsen`, for the separating
horizontal contour used in Astra (G). The rank factorial is absorbed in the measure. -/
theorem gustafson_identity (N : ℕ) (A B : Fin (N + 2) → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) :
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) ∧
      (∫ w, gustafsonNumerator A B w ∂sklyaninMeasure N) = gustafsonValue A B := by
  induction N with
  | zero =>
    obtain ⟨C, hC⟩ := gustafson_proportional 0
    -- Rank zero has empty products and a single point of volume one.
    have hbase : (measureDenominator 0 : ℂ)⁻¹ *
        (∫ v : Fin 0 → ℝ, lowerKernel v) = 1 := by
      simp [measureDenominator, lowerKernel, rho, Measure.volume_pi_eq_dirac (fun _ : Fin 0 => (0 : ℝ))]
    have hI := (scaled_limit 0).2.2
    rw [hbase] at hI
    have hV := (scaled_value_limit 0).const_mul C
    have hCeq : C = 1 := by
      have hlim := hI.congr' (by
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
        rw [(hC _ _ (pinchingParameters_pos ht) (pinchingParameters_pos ht)).2])
      simp only [mul_left_comm C] at hV
      simpa [gamma_two] using (tendsto_nhds_unique hV hlim)
    exact ⟨(hC A B hA hB).1, by simpa only [hCeq, one_mul] using (hC A B hA hB).2⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := gustafson_proportional (n+1)
    have hlow := ih (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)
    have htransfer := (transfer_density hlow.1).2
    simp_rw [← lowerKernel_succ] at htransfer
    rw [hlow.2, value_constant_one] at htransfer
    -- Both the scaled integral and the proposed quotient reduce to the same
    -- lower-rank value, which is nonzero in the positive half-plane.
    have hI := (scaled_limit (n+1)).2.2
    rw [← htransfer] at hI
    have hV := (scaled_value_limit (n+1)).const_mul C
    have hlim := hI.congr' (by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      rw [(hC _ _ (pinchingParameters_pos ht) (pinchingParameters_pos ht)).2])
    simp only [mul_left_comm C] at hV
    have hnz : (Gamma (2 * (↑(n + 1) + 1 : ℂ)))⁻¹ ≠ 0 := by
      apply inv_ne_zero
      apply Gamma_ne_zero_of_re_pos
      rw [show (2 : ℂ) = (2 : ℝ) by norm_num, re_ofReal_mul, add_re, natCast_re, one_re]
      positivity
    have hCeq : C = 1 := mul_right_cancel₀ hnz
      ((tendsto_nhds_unique hV hlim).trans (one_mul _).symm)
    exact ⟨(hC A B hA hB).1, by simpa only [hCeq, one_mul] using (hC A B hA hB).2⟩

end

end PathLaws.Whittaker
