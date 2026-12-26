module

public import ExtremeDecomposition.ReverseMartingale
public import Mathlib.Data.Set.FiniteExhaustion
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

private abbrev EarlierRat (T : ℝ) := {q : ℚ // (q : ℝ) < T}

private def ratTime {T : ℝ} (q : EarlierRat T) : Set.Iic T := ⟨q.1, q.2.le⟩

private theorem ratTime_strictMono (T : ℝ) : StrictMono (@ratTime T) :=
  fun _ _ h => Rat.cast_lt.mpr h

private theorem eventually_atBot_Iic {T : ℝ} {p : Set.Iic T → Prop} (b : ℝ)
    (h : ∀ r : Set.Iic T, r.1 ≤ b → p r) :
    ∀ᶠ r in comap (fun r : Set.Iic T => r.1) atBot, p r :=
  eventually_comap.mpr (eventually_atBot.mpr ⟨b, fun _ hy r hr => h r (hr.trans_le hy)⟩)

/-- A closed bound on rational times before a cutoff also holds on the real tail. -/
private theorem eventually_mem_closed_of_rat {T : ℝ} {f : Set.Iic T → ℝ}
    (hf : Continuous f) {C : Set ℝ} (hC : IsClosed C) (q : EarlierRat T)
    (h : ∀ r : EarlierRat T, r < q → f (ratTime r) ∈ C) :
    ∀ᶠ r in comap (fun r : Set.Iic T => r.1) atBot, f r ∈ C := by
  apply eventually_atBot_Iic q.1
  intro r hr
  obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto r.1
  let v : ℕ → EarlierRat T := fun n => ⟨u n, (hu n).trans_le r.2⟩
  have hv : Tendsto (fun n => ratTime (v n)) atTop (𝓝 r) :=
    tendsto_subtype_rng.mpr hlim
  exact hC.mem_of_tendsto (hf.continuousAt.tendsto.comp hv)
    (Eventually.of_forall fun n => h (v n) (Rat.cast_lt.mp ((hu n).trans_le hr)))

/-- Finite rational upcrossings and convergence along one cofinal sequence determine
the limit of a continuous path on the whole earlier half-line. -/
private theorem tendsto_of_no_rat_upcrossings {T : ℝ} {f : Set.Iic T → ℝ}
    (hf : Continuous f) {u : ℕ → EarlierRat T}
    (hu : ∀ q : EarlierRat T, ∀ᶠ n in atTop, u n < q)
    {L : ℝ} (hlim : Tendsto (fun n => f (ratTime (u n))) atTop (𝓝 L))
    (hcross : ∀ a b : ℚ, a < b →
      ¬ ((∀ q : EarlierRat T, ∃ r < q, f (ratTime r) < (a : ℝ)) ∧
         (∀ q : EarlierRat T, ∃ r < q, (b : ℝ) < f (ratTime r)))) :
    Tendsto f (comap (fun r : Set.Iic T => r.1) atBot) (𝓝 L) := by
  rw [tendsto_order] at hlim ⊢
  constructor
  · intro x hx
    obtain ⟨a, hxa, haL⟩ := exists_rat_btwn hx
    obtain ⟨b, hab, hbL⟩ := exists_rat_btwn haL
    -- The cofinal sequence visits above b arbitrarily early.
    have hhigh (q : EarlierRat T) : ∃ r < q, (b : ℝ) < f (ratTime r) := by
      obtain ⟨n, hn, hbn⟩ := ((hu q).and (hlim.1 b hbL)).exists
      exact ⟨u n, hn, hbn⟩
    have htail : ∃ q : EarlierRat T, ∀ r < q, (a : ℝ) ≤ f (ratTime r) := by
      by_contra! hlow
      exact hcross a b (Rat.cast_lt.mp hab) ⟨hlow, hhigh⟩
    obtain ⟨q, hq⟩ := htail
    exact (eventually_mem_closed_of_rat hf isClosed_Ici q hq).mono
      (fun _ hr => hxa.trans_le hr)
  · intro x hx
    obtain ⟨b, hLb, hbx⟩ := exists_rat_btwn hx
    obtain ⟨a, hLa, hab⟩ := exists_rat_btwn hLb
    -- The cofinal sequence visits below a arbitrarily early.
    have hlow (q : EarlierRat T) : ∃ r < q, f (ratTime r) < (a : ℝ) := by
      obtain ⟨n, hn, han⟩ := ((hu q).and (hlim.2 a hLa)).exists
      exact ⟨u n, hn, han⟩
    have htail : ∃ q : EarlierRat T, ∀ r < q, f (ratTime r) ≤ (b : ℝ) := by
      by_contra! hhigh
      exact hcross a b (Rat.cast_lt.mp hab) ⟨hlow, hhigh⟩
    obtain ⟨q, hq⟩ := htail
    exact (eventually_mem_closed_of_rat hf isClosed_Iic q hq).mono
      (fun _ hr => hr.trans_lt hbx)

/-- Order each finite rational set from earlier to later for Doob's estimate.
Use the same terminal time for all sets, so the resulting bound is uniform. -/
private theorem ae_no_rat_upcrossings {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ}
    (ℱ : Set.Iic T → MeasurableSpace Ω) (hmono : Monotone ℱ) (hle : ∀ r, ℱ r ≤ mΩ)
    (Y : Ω → ℝ) (M : Set.Iic T → Ω → ℝ) (hM : ∀ r, M r =ᵐ[μ] μ[Y | ℱ r])
    (q₀ : EarlierRat T) : ∀ᵐ ω ∂μ, ∀ a b : ℚ, a < b →
      ¬ ((∀ q : EarlierRat T, ∃ r < q, M (ratTime r) ω < (a : ℝ)) ∧
         (∀ q : EarlierRat T, ∃ r < q, (b : ℝ) < M (ratTime r) ω)) := by
  classical
  let E := (Set.to_countable (Set.univ : Set (EarlierRat T))).finiteExhaustion
  let S (n : ℕ) := (E.finite n).toFinset
  let τ (n i : ℕ) : Set.Iic T :=
    if hi : i < (S n).card then ratTime ((S n).orderEmbOfFin rfl ⟨i, hi⟩)
    else ⟨T, le_rfl⟩
  have hτ (n : ℕ) : Monotone (τ n) := by
    intro i j hij
    by_cases hj : j < (S n).card
    · simp only [τ, dite_eq_left (hij.trans_lt hj), dite_eq_left hj]
      exact (ratTime_strictMono T).monotone (((S n).orderEmbOfFin rfl).monotone hij)
    · calc
        τ n i ≤ ⟨T, le_rfl⟩ := (τ n i).2
        _ = τ n j := by simp only [τ, dite_eq_right hj]
  have hcover (q : EarlierRat T) :
      ∀ᶠ n in atTop, ∃ i < (S n).card, τ n i = ratTime q := by
    have hq : q ∈ ⋃ n, E n := by rw [E.iUnion_eq]; exact Set.mem_univ _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
    filter_upwards [eventually_ge_atTop n] with m hm
    have hmem : q ∈ (S m : Set (EarlierRat T)) := (E.finite m).mem_toFinset.mpr (E.mono hm hn)
    obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin (S m) rfl).symm ▸ hmem
    exact ⟨i, i.2, by simpa only [τ, dite_eq_left i.2, Fin.eta] using congrArg ratTime hi⟩
  let X (n i : ℕ) : Ω → ℝ := μ[Y | ℱ (τ n i)]
  let G (n : ℕ) : Filtration ℕ mΩ := ⟨ℱ ∘ τ n, hmono.comp (hτ n), fun i => hle (τ n i)⟩
  have hmart (n : ℕ) : Martingale (X n) (G n) μ := martingale_condExp Y (G n) μ
  have hversions : ∀ᵐ ω ∂μ, ∀ q : EarlierRat T, M (ratTime q) ω = μ[Y | ℱ (ratTime q)] ω :=
    ae_all_iff.mpr (fun q => hM (ratTime q))
  simp only [ae_all_iff, eventually_imp_distrib_left]
  intro a b hab
  have hab' : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
  let C (n : ℕ) (ω : Ω) : ℝ := upcrossingsBefore a b (X n) (S n).card ω
  have hCint (n : ℕ) : Integrable (C n) μ :=
    (hmart n).stronglyAdapted.integrable_upcrossingsBefore hab'
  -- Doob's estimate bounds the expected count by the terminal positive part.
  have hbound (n : ℕ) : (∫ ω, C n ω ∂μ) ≤
      (∫ ω, (μ[Y | ℱ ⟨T, le_rfl⟩] ω - a)⁺ ∂μ) / ((b : ℝ) - a) := by
    have hdoob := (hmart n).submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part
      a b (S n).card
    have hterminal : τ n (S n).card = ⟨T, le_rfl⟩ := by
      simp only [τ, dite_eq_right (lt_irrefl _)]
    change ((b : ℝ) - a) * (∫ ω, C n ω ∂μ) ≤
      ∫ ω, (μ[Y | ℱ (τ n (S n).card)] ω - a)⁺ ∂μ at hdoob
    rw [hterminal] at hdoob
    apply (le_div_iff₀ (sub_pos.mpr hab')).mpr
    rw [mul_comm]
    exact hdoob
  have hLp (n : ℕ) : eLpNorm (C n) 1 μ ≤
      ENNReal.ofReal ((∫ ω, (μ[Y | ℱ ⟨T, le_rfl⟩] ω - a)⁺ ∂μ) / ((b : ℝ) - a)) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hCint n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hCint n)]
    have hnorm (ω : Ω) : ‖C n ω‖ = C n ω := Real.norm_of_nonneg (Nat.cast_nonneg _)
    simp only [hnorm]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  filter_upwards [hversions, ae_bdd_liminf_atTop_of_eLpNorm_bdd one_ne_zero hLp] with ω heq hfinite
  intro hosc
  -- Each prescribed number of crossing pairs appears in all sufficiently large grids.
  have hcount (k : ℕ) (q : EarlierRat T) :
      ∀ᶠ n in atTop, ∃ i < (S n).card,
        τ n i = ratTime q ∧ k ≤ upcrossingsBefore a b (X n) i ω := by
    induction k generalizing q with
    | zero =>
      filter_upwards [hcover q] with n ⟨i, hi, hq⟩
      exact ⟨i, hi, hq, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨u, huq, hu⟩ := hosc.2 q
      obtain ⟨l, hlu, hl⟩ := hosc.1 u
      filter_upwards [ih l, hcover u, hcover q] with n ⟨i, _, hi, hk⟩ ⟨j, _, hj⟩ ⟨m, hm, hq⟩
      have hij : i < j :=
        (hτ n).reflect_lt (hi.symm ▸ hj.symm ▸ (ratTime_strictMono T) hlu)
      have hjm : j < m :=
        (hτ n).reflect_lt (hj.symm ▸ hq.symm ▸ (ratTime_strictMono T) huq)
      have hlow : X n i ω < (a : ℝ) := by simpa only [X, hi, ← heq l] using hl
      have hhigh : (b : ℝ) < X n j ω := by simpa only [X, hj, ← heq u] using hu
      have hstep := upcrossingsBefore_lt_of_exists_upcrossing hab' le_rfl hlow hij.le hhigh
      exact ⟨m, hm, hq, (Nat.succ_le_of_lt (hk.trans_lt hstep)).trans
        (upcrossingsBefore_mono hab' (Nat.succ_le_of_lt hjm) ω)⟩
  -- Arbitrarily many crossings would force an infinite lower limit of the counts.
  have hinfty (k : ℕ) : (k : ℝ≥0∞) ≤ liminf (fun n => ‖C n ω‖ₑ) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hcount k q₀] with n ⟨i, hi, _, hk⟩
    simpa only [C, Real.enorm_natCast, Nat.cast_le] using
      hk.trans (upcrossingsBefore_mono hab' hi.le ω)
  rw [← ENNReal.iSup_natCast] at hfinite
  exact (not_lt_of_ge (iSup_le hinfty)) hfinite

/-- The almost-sure martingale limit invoked at `eq:polyMG` follows first along a
cofinal rational sequence from `tendsto_ae_condExp_of_antitone_provider`. Rational
upcrossings and path continuity extend it to all real earlier times. The accompanying
L¹ convergence is included for the downstream expectation arguments. -/
theorem tendsto_reverse_condExp_real_of_continuous
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℝ) (ℱ : Set.Iic T → MeasurableSpace Ω)
    (hmono : Monotone ℱ) (hle : ∀ r, ℱ r ≤ mΩ)
    (Y : Ω → ℝ) (hY : Integrable Y μ)
    (M : Set.Iic T → Ω → ℝ)
    (hM : ∀ r, M r =ᵐ[μ] μ[Y | ℱ r])
    (hc : ∀ᵐ ω ∂μ, Continuous (fun r => M r ω)) :
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun r => M r ω)
        (Filter.comap (fun r : Set.Iic T => r.1) atBot) (𝓝 (L ω))) ∧
      (∀ r, Integrable (fun ω => |M r ω - L ω|) μ) ∧
      Tendsto (fun r => ∫ ω, |M r ω - L ω| ∂μ)
        (Filter.comap (fun r : Set.Iic T => r.1) atBot) (𝓝 0) := by
  -- Sample at a decreasing cofinal sequence of rational times below T.
  obtain ⟨q₀, hq₀⟩ := exists_rat_lt T
  let u (n : ℕ) : EarlierRat T :=
    ⟨q₀ - n, (Rat.cast_sub q₀ (n : ℚ)).trans_lt (by simpa using
      (sub_le_self (q₀ : ℝ) (Nat.cast_nonneg n)).trans_lt hq₀)⟩
  let r (n : ℕ) := ratTime (u n)
  have hr (n : ℕ) : (r n).1 = (q₀ : ℝ) - n := by simp [r, ratTime, u]
  have hanti : Antitone r := by
    intro n m hnm
    change (r m).1 ≤ (r n).1
    simpa only [hr] using sub_le_sub_left (Nat.cast_le.mpr hnm) (q₀ : ℝ)
  have hbelow (x : ℝ) : ∀ᶠ n in atTop, (r n).1 < x := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((q₀ : ℝ) - x)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hr, sub_lt_comm]
    exact hN.trans_le (Nat.cast_le.mpr hn)
  let F (n : ℕ) := ℱ (r n)
  have hF : Antitone F := fun _ _ h => hmono (hanti h)
  have hFle (n : ℕ) : F n ≤ mΩ := hle (r n)
  let mTail := ⨅ n, F n
  let X (s : Set.Iic T) : Ω → ℝ := μ[Y | ℱ s]
  let L : Ω → ℝ := μ[Y | mTail]
  have hLint : Integrable L μ := integrable_condExp
  have hMi (s : Set.Iic T) : Integrable (M s) μ :=
    integrable_condExp.congr (hM s).symm
  have hMsub (s : Set.Iic T) : Integrable (fun ω => |M s ω - L ω|) μ :=
    ((hMi s).sub hLint).abs
  refine ⟨L, hLint, ?_, hMsub, ?_⟩
  · -- Dynkin's almost-sure limit identifies the limit on the cofinal sequence.
    have hseq := @ExtremeDecomposition.tendsto_ae_condExp_of_antitone_provider
      Ω mΩ μ ‹IsProbabilityMeasure μ› F hF hFle Y hY
    have heq : ∀ᵐ ω ∂μ, ∀ n, M (r n) ω = X (r n) ω := ae_all_iff.mpr (fun n => hM (r n))
    have hno := @ae_no_rat_upcrossings Ω mΩ μ ‹IsProbabilityMeasure μ› T
      ℱ hmono hle Y M hM ⟨q₀, hq₀⟩
    filter_upwards [hc, hseq, heq, hno] with ω hcont hlim hω hcross
    apply tendsto_of_no_rat_upcrossings hcont (u := u) _ _ hcross
    · intro q
      exact (hbelow q.1).mono (fun _ hn => Rat.cast_lt.mp hn)
    · exact hlim.congr (fun n => (hω n).symm)
  · -- The limiting field is below every past field by cofinality.
    have hTail (s : Set.Iic T) : mTail ≤ ℱ s := by
      obtain ⟨n, hn⟩ := (hbelow s.1).exists
      exact (iInf_le F n).trans (hmono hn.le)
    have hproj (s : Set.Iic T) : μ[L | ℱ s] = L :=
      condExp_of_stronglyMeasurable (hle s) (stronglyMeasurable_condExp.mono (hTail s)) hLint
    -- The tower property contracts the L¹ distance at every earlier time.
    have hcontract (s : Set.Iic T) (n : ℕ) (hs : s ≤ r n) :
        (∫ ω, |M s ω - L ω| ∂μ) ≤ ∫ ω, |X (r n) ω - L ω| ∂μ := by
      have he : μ[X (r n) - L | ℱ s] =ᵐ[μ] M s - L := by
        refine (condExp_sub integrable_condExp hLint _).trans ?_
        rw [hproj s]
        exact ((condExp_condExp_of_le (hmono hs) (hle (r n))).trans (hM s).symm).sub
          EventuallyEq.rfl
      exact (integral_congr_ae (he.fun_comp abs)).symm.le.trans
        (integral_abs_condExp_le (X (r n) - L))
    -- Dynkin's L¹ limit makes this bound arbitrarily small on the real tail.
    have hseq := @ExtremeDecomposition.tendsto_eLpNorm_condExp_of_antitone_provider
      Ω mΩ μ ‹IsProbabilityMeasure μ› F hF hFle Y hY
    have hreal : Tendsto (fun n => ∫ ω, |X (r n) ω - L ω| ∂μ) atTop (𝓝 0) := by
      have hnorm (n : ℕ) : Integrable (X (r n) - L) μ := integrable_condExp.sub hLint
      have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hseq
      simp only [ENNReal.toReal_zero] at hto
      refine hto.congr (fun n => ?_)
      change (eLpNorm (X (r n) - L) 1 μ).toReal = _
      rw [MeasureTheory.toReal_eLpNorm,
        MeasureTheory.lpNorm_one_eq_integral_norm (hnorm n).aestronglyMeasurable]
      simp only [Real.norm_eq_abs, Pi.sub_apply]
    refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall (fun _ =>
      hx.trans_le (integral_nonneg fun _ => abs_nonneg _)), fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := (hreal.eventually (gt_mem_nhds hε)).exists
    exact eventually_atBot_Iic (r n).1 (fun s hs => (hcontract s n hs).trans_lt hn)

end KPZErgodicity
