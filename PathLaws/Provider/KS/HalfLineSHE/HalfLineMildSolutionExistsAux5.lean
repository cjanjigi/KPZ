module

public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionExistsAux4
public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionExistsAux3
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineMildSolution
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

local notation "Q" => (volume : Measure (ℝ × ℝ))

private theorem add_sq_le_four (a b : ℝ≥0∞) :
    (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  calc
    _ ≤ (2 * max a b) ^ 2 := by
      rw [two_mul]
      exact pow_le_pow_left' (add_le_add (le_max_left _ _) (le_max_right _ _)) 2
    _ ≤ _ := by
      rw [mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
      gcongr
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left zero_le
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right zero_le

private theorem picard_moment_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ) (hW : IsWhiteNoise P W)
    (σ : HalfLineSign) (θ : ℝ)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (U : ℕ → halfLineDomain σ → Ω → ℝ)
    (hseedM : HasHalfLineSecondMomentBound P σ θ (U 0))
    (hseed : ∀ (p : halfLineInterior σ) (ω : Ω),
      IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} ∧
        U 0 p.1 ω = ∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y)
    (hrec : ∀ (n : ℕ) (p : halfLineInterior σ),
      ∃ X : walshDomain P 0 (noiseFiltration P W 0),
        ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q]
          killedWalshIntegrand σ (U n) p ∧
        U (n + 1) p.1 =ᵐ[P] fun ω => U 0 p.1 ω + J X ω)
    (r : ℝ) (hr : 2 ≤ r) (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ≥0, ∀ n (p : halfLineInterior σ), p.1.1.1 ≤ T →
      eLpNorm (U n p.1) (ENNReal.ofReal r) P ^ 2 ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * σ.1 * θ * p.1.1.2)) := by
  let E := ENNReal.ofReal r
  have hE : 1 ≤ E := by simpa [E] using (ENNReal.ofReal_le_ofReal (show 1 ≤ r by linarith))
  have hE₀ : E ≠ 0 := (zero_lt_one.trans_le hE).ne'
  -- The deterministic seed has the same norm in every finite exponent.
  obtain ⟨C, hC⟩ := hseedM T hT
  have hseedBound (p : halfLineInterior σ) (hp : p.1.1.1 ≤ T) :
      eLpNorm (U 0 p.1) E P ^ 2 ≤ ENNReal.ofReal (max C 0 * Real.exp (2 * σ.1 * θ * p.1.1.2)) := by
    let a := ∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y
    have he : U 0 p.1 = fun _ => a := funext fun ω => (hseed p ω).2
    have hb := (hC p hp).2
    rw [he] at hb ⊢
    simp only [integral_const, probReal_univ, one_smul] at hb
    rw [eLpNorm_const a hE₀ (NeZero.ne P), measure_univ, ENNReal.one_rpow, mul_one,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hb.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  let B := ENNReal.ofReal (r - 1) *
    eLpNorm (fun u : ℝ => u) E (gaussianReal 0 1) ^ 2
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (memLp_id_gaussianReal' E ENNReal.ofReal_ne_top).eLpNorm_lt_top.ne)
  obtain ⟨K, hK, hkernel⟩ := killedWalsh_mixedNormSq_le P σ θ T r
  obtain ⟨rate, hrate, htime⟩ := exists_exp_time_contraction (2 * B.toReal * K + 1) (by positivity)
  let D := 8 * max C 0
  let b := fun s => D * Real.exp (rate * s)
  have hb : Measurable b := by fun_prop
  have hb0 (s : ℝ) : 0 ≤ b s := by dsimp [b, D]; positivity
  have hbt {s : ℝ} (hs : s ≤ T) : b s ≤ b T :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hrate.le))
      (by dsimp [D]; positivity)
  have hseedSmall (p : halfLineInterior σ) (hp : p.1.1.1 ≤ T) :
      eLpNorm (U 0 p.1) E P ^ 2 ≤
        ENNReal.ofReal (b p.1.1.1 / 8 * Real.exp (2 * σ.1 * θ * p.1.1.2)) := by
    apply (hseedBound p hp).trans
    apply ENNReal.ofReal_le_ofReal
    have he := Real.one_le_exp (x := rate * p.1.1.1) (mul_nonneg hrate.le p.2.1.le)
    have hl := mul_le_mul_of_nonneg_left he (le_max_right C 0)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    dsimp [b, D]
    linarith
  -- The time profile is invariant under one Picard step by the weighted Volterra estimate.
  have hind (n : ℕ) (p : halfLineInterior σ) (hp : p.1.1.1 ≤ T) :
      eLpNorm (U n p.1) E P ^ 2 ≤
        ENNReal.ofReal (b p.1.1.1 * Real.exp (2 * σ.1 * θ * p.1.1.2)) := by
    induction n generalizing p with
    | zero =>
      apply (hseedSmall p hp).trans
      apply ENNReal.ofReal_le_ofReal
      gcongr
      exact div_le_self (hb0 _) (by norm_num)
    | succ n ih =>
      obtain ⟨X, hX, hstep⟩ := hrec n p
      obtain ⟨_, hk⟩ := hkernel (U n) b hb
        ⟨b T, fun s hs => ⟨hb0 s, hbt hs.2⟩⟩ ih p hp X hX
      let w := Real.exp (2 * σ.1 * θ * p.1.1.2)
      let I := ∫ s in Ioo 0 p.1.1.1, b s / Real.sqrt (p.1.1.1 - s)
      have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioo fun s _ =>
        div_nonneg (hb0 s) (Real.sqrt_nonneg _)
      have htime' : (2 * B.toReal * K + 1) * I ≤ b p.1.1.1 / 4 := by
        have h := (htime _ p.2.1 D (by dsimp [D]; positivity)).2
        dsimp only [I, b]
        linarith
      have hread : eLpNorm (J X : Ω → ℝ) E P ^ 2 ≤ ENNReal.ofReal (b p.1.1.1 / 8 * w) := by
        have hfin := hk.trans_lt ENNReal.ofReal_lt_top
        refine (walsh_readout_moment_le_of_mixedNorm P W hW J hJ r hr X hfin).trans ?_
        change B * walshMNormSq P E X ≤ _
        refine (mul_le_mul' le_rfl hk).trans ?_
        change B * ENNReal.ofReal (K * w * I) ≤ _
        rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        apply ENNReal.ofReal_le_ofReal
        have hc : B.toReal * K * I ≤ b p.1.1.1 / 8 := by
          linarith only [htime', hI]
        calc
          B.toReal * (K * w * I) = (B.toReal * K * I) * w := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      have htri := eLpNorm_add_le (f := U 0 p.1) (g := (J X : Ω → ℝ)) (μ := P) hE
      rw [eLpNorm_congr_ae hstep]
      refine (pow_le_pow_left' htri 2).trans ((add_sq_le_four _ _).trans ?_)
      have hsmall := add_le_add (hseedSmall p hp) hread
      change _ ≤ ENNReal.ofReal (b p.1.1.1 * w)
      refine (mul_le_mul' le_rfl hsmall).trans ?_
      have hnonneg : 0 ≤ b p.1.1.1 / 8 * w := by dsimp only [w]; positivity
      rw [← ENNReal.ofReal_add hnonneg hnonneg, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
      apply ENNReal.ofReal_le_ofReal
      linarith
  let Cbound : ℝ≥0 := ⟨b T, hb0 T⟩
  refine ⟨Cbound, fun n p hp => (hind n p hp).trans ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal (p := Cbound), ← ENNReal.ofReal_mul Cbound.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hbt hp) (Real.exp_pos _).le)

private theorem integral_sq_toLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, |f ω| ^ 2 ∂P) = ‖hf.toLp f‖ ^ 2 := by
  rw [← (integral_sq_eq_norm_sq (hf.toLp f)).2]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  rw [hω, sq_abs]

-- The pointwise limit can be read from the full sequence because its increments are summable.
private theorem exists_geometric_L2_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ n, MemLp (f n) 2 P) (B : ℝ)
    (hB : ∀ n, dist ((hf n).toLp (f n)) ((hf (n + 1)).toLp (f (n + 1))) ≤ B * (1 / 2 : ℝ) ^ n) :
    ∃ L : Lp ℝ 2 P, (∀ n, dist ((hf n).toLp (f n)) L ≤ 2 * B * (1 / 2 : ℝ) ^ n) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (L ω))) := by
  let Y := fun n => (hf n).toLp (f n)
  obtain ⟨L, hlim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) B (by norm_num) hB)
  refine ⟨L, fun n => ?_, ?_⟩
  · have h := dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) B (by norm_num) hB hlim n
    exact h.trans_eq (by ring)
  have hnorm (n : ℕ) : eLpNorm (f (n + 1) - f n) 2 P ≤
      ENNReal.ofReal (B * (1 / 2 : ℝ) ^ n) := by
    have he : f (n + 1) - f n =ᵐ[P] (Y (n + 1) : Ω → ℝ) - (Y n : Ω → ℝ) :=
      ((hf (n + 1)).coeFn_toLp.sub (hf n).coeFn_toLp).symm
    rw [eLpNorm_congr_ae he, ← Lp.edist_def, edist_comm, Lp.edist_dist]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hsum : ∑' n, eLpNorm (f (n + 1) - f n) 2 P ≠ ⊤ :=
    ne_top_of_le_ne_top
      (((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left B).tsum_ofReal_ne_top)
      (ENNReal.tsum_le_tsum hnorm)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hsum,
    ae_all_iff.mpr (fun n => (hf n).coeFn_toLp), hae] with ω hsumω hY hsub
  have hpoint : Tendsto (fun n => f n ω) atTop (𝓝 (f 0 ω + ∑' n, (f (n + 1) ω - f n ω))) := by
    have h := hsumω.of_norm.tendsto_sum_tsum_nat.const_add (f 0 ω)
    refine h.congr fun n => ?_
    simp only [Pi.sub_apply]
    rw [Finset.sum_range_sub (fun i => f i ω)]
    ring
  have hsub' : Tendsto (fun n => f (ns n) ω) atTop (𝓝 (L ω)) := by
    exact hsub.congr fun n => hY (ns n)
  rwa [tendsto_nhds_unique (hpoint.comp hns.tendsto_atTop) hsub'] at hpoint

-- The same pointwise limsup works on every finite horizon.
private theorem picard_limit_estimate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ) (σ : HalfLineSign) (θ : ℝ)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (U : ℕ → halfLineDomain σ → Ω → ℝ)
    (hU : ∀ n, IsHalfLineField P W σ (U n) ∧ HasHalfLineSecondMomentBound P σ θ (U n) ∧
      HasHalfLineTraces σ θ (U n))
    (hconv : ∀ (n : ℕ) (p : halfLineInterior σ),
      ∃ X : walshDomain P 0 (noiseFiltration P W 0),
        ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q]
          killedWalshIntegrand σ (U n) p ∧
        U (n + 1) p.1 =ᵐ[P] fun ω => U 0 p.1 ω + J X ω) :
    ∃ V : halfLineDomain σ → Ω → ℝ,
      IsHalfLineField P W σ V ∧ HasHalfLineTraces σ θ V ∧ HasHalfLineSecondMomentBound P σ θ V ∧
      (∀ p : halfLineInterior σ, ∀ᵐ ω ∂P,
        Tendsto (fun n => U n p.1 ω) atTop (𝓝 (V p.1 ω))) ∧
      ∀ T > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (p : halfLineInterior σ), p.1.1.1 ≤ T →
        Integrable (fun ω => |U n p.1 ω - V p.1 ω| ^ 2) P ∧
        (∫ ω, |U n p.1 ω - V p.1 ω| ^ 2 ∂P) ≤
          C * (1 / 4 : ℝ) ^ n * Real.exp (2 * σ.1 * θ * p.1.1.2) := by
  let V := fun p ω => limsup (fun n => U n p ω) atTop
  have hV : IsHalfLineField P W σ V :=
    ⟨Measurable.limsup (fun n => (hU n).1.1), fun p => Measurable.limsup (fun n => (hU n).1.2 p)⟩
  have htraces : HasHalfLineTraces σ θ V := by
    intro p ω
    constructor
    · intro ht
      simp only [V, (fun n => ((hU n).2.2 p ω).1 ht), limsup_const]
    · intro hx
      simp only [V, (fun n => ((hU n).2.2 p ω).2 hx), limsup_const]
  have hLp (n : ℕ) (p : halfLineInterior σ) : MemLp (U n p.1) 2 P := by
    obtain ⟨_, hC⟩ := (hU n).2.1 p.1.1.1 p.2.1
    have hmeas : Measurable (U n p.1) := (hU n).1.1.comp measurable_prodMk_right
    apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
    simpa only [sq_abs] using (hC p le_rfl).1
  have hquant (T : ℝ) (hT : 0 < T) :
      ∃ C ≥ (0 : ℝ), ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
        ∃ L : Lp ℝ 2 P, (∀ᵐ ω ∂P, Tendsto (fun n => U n p.1 ω) atTop (𝓝 (L ω))) ∧ ∀ n,
          dist ((hLp n p).toLp (U n p.1)) L ^ 2 ≤
            C * (1 / 4 : ℝ) ^ n * Real.exp (2 * σ.1 * θ * p.1.1.2) := by
    obtain ⟨D, hD, rate, hrate, hdiff⟩ :=
      picard_difference_estimate P W σ θ T J U (fun n => ⟨(hU n).1, (hU n).2.1⟩) hconv hT
    let A := Real.sqrt (D * Real.exp (rate * T))
    have hA : A ^ 2 = D * Real.exp (rate * T) := Real.sq_sqrt (by positivity)
    refine ⟨4 * A ^ 2, by positivity, fun p hp => ?_⟩
    let B := A * Real.exp (σ.1 * θ * p.1.1.2)
    have hpow (n : ℕ) : (B * (1 / 2 : ℝ) ^ n) ^ 2 =
        (D * Real.exp (rate * T) * (1 / 4 : ℝ) ^ n) * Real.exp (2 * σ.1 * θ * p.1.1.2) := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, show (1 / 2 : ℝ)^2 = 1 / 4 by norm_num]
      dsimp only [B]
      rw [mul_pow, hA, ← Real.exp_nat_mul]
      push_cast
      rw [show (2 : ℝ) * (σ.1 * θ * p.1.1.2) = 2 * σ.1 * θ * p.1.1.2 by ring]
      ac_rfl
    have hdist (n : ℕ) :
        dist ((hLp n p).toLp (U n p.1)) ((hLp (n + 1) p).toLp (U (n + 1) p.1)) ≤
          B * (1 / 2 : ℝ) ^ n := by
      rw [dist_comm, dist_eq_norm]
      have he : ((hLp (n + 1) p).sub (hLp n p)).toLp (U (n + 1) p.1 - U n p.1) =
          (hLp (n + 1) p).toLp (U (n + 1) p.1) - (hLp n p).toLp (U n p.1) := by
        apply Lp.ext
        exact (((hLp (n + 1) p).sub (hLp n p)).coeFn_toLp.trans
          (((hLp (n + 1) p).coeFn_toLp.sub (hLp n p).coeFn_toLp).symm.trans
            (Lp.coeFn_sub _ _).symm))
      have hh := (hdiff n p hp).2
      rw [← he, ← Real.sqrt_sq (norm_nonneg _), ← integral_sq_toLp]
      rw [← Real.sqrt_sq (show 0 ≤ B * (1 / 2 : ℝ)^n by dsimp only [B, A]; positivity), hpow]
      apply Real.sqrt_le_sqrt
      refine hh.trans ?_
      have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hrate.le)
      calc
        _ ≤ D * (1 / 4 : ℝ) ^ n * Real.exp (rate * T) * Real.exp (2 * σ.1 * θ * p.1.1.2) := by gcongr
        _ = _ := by ring
    obtain ⟨L, hL, hVe⟩ := exists_geometric_L2_limit P (fun n => U n p.1)
      (fun n => hLp n p) B hdist
    refine ⟨L, hVe, fun n => (pow_le_pow_left₀ dist_nonneg (hL n) 2).trans_eq ?_⟩
    rw [show 2 * B * (1 / 2 : ℝ) ^ n = 2 * (B * (1 / 2 : ℝ) ^ n) by ring,
      mul_pow, hpow, ← hA]
    ring
  refine ⟨V, hV, htraces, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨C, hC, hlimit⟩ := hquant T hT
    obtain ⟨C₀, hC₀⟩ := (hU 0).2.1 T hT
    refine ⟨2 * (C + C₀), fun p hp => ?_⟩
    obtain ⟨L, hpoint, hdist⟩ := hlimit p hp
    have hVe : V p.1 =ᵐ[P] L := hpoint.mono fun _ h => h.limsup_eq
    have hvLp : MemLp (V p.1) 2 P := (Lp.memLp L).ae_eq hVe.symm
    refine ⟨by simpa only [sq_abs] using (memLp_two_iff_integrable_sq hvLp.aestronglyMeasurable).mp hvLp, ?_⟩
    have heq : hvLp.toLp (V p.1) = L := Lp.ext (hvLp.coeFn_toLp.trans hVe)
    rw [integral_sq_toLp hvLp, heq]
    let Y₀ := (hLp 0 p).toLp (U 0 p.1)
    have hB₀ := (hC₀ p hp).2
    rw [integral_sq_toLp (hLp 0 p)] at hB₀
    have hB := hdist 0
    simp only [pow_zero, mul_one] at hB
    have htriangle : ‖L‖ ≤ dist Y₀ L + ‖Y₀‖ := by
      simpa only [dist_zero_right, dist_comm L Y₀] using dist_triangle L Y₀ (0 : Lp ℝ 2 P)
    calc
      _ ≤ (dist Y₀ L + ‖Y₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htriangle _
      _ ≤ 2 * (dist Y₀ L ^ 2 + ‖Y₀‖ ^ 2) := by nlinarith [sq_nonneg (dist Y₀ L - ‖Y₀‖)]
      _ ≤ _ := by dsimp only [Y₀]; linarith
  · intro p
    obtain ⟨_, _, hlimit⟩ := hquant _ p.2.1
    obtain ⟨L, hpoint, _⟩ := hlimit p le_rfl
    exact hpoint.mono fun ω h => by change Tendsto _ _ (𝓝 (limsup _ _)); rw [h.limsup_eq]; exact h
  · intro T hT
    obtain ⟨C, hC, hlimit⟩ := hquant T hT
    refine ⟨C, hC, fun n p hp => ?_⟩
    obtain ⟨L, hpoint, hdist⟩ := hlimit p hp
    have hVe : V p.1 =ᵐ[P] L := hpoint.mono fun _ h => h.limsup_eq
    have hsub : (fun ω => U n p.1 ω - V p.1 ω) =ᵐ[P]
        (((hLp n p).toLp (U n p.1) - L : Lp ℝ 2 P) : Ω → ℝ) :=
      ((hLp n p).coeFn_toLp.symm.sub hVe).trans (Lp.coeFn_sub _ _).symm
    have hi := (Lp.memLp ((hLp n p).toLp (U n p.1) - L)).ae_eq hsub.symm
    refine ⟨by simpa only [sq_abs] using (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi, ?_⟩
    rw [integral_sq_toLp hi, Lp.ext (hi.coeFn_toLp.trans hsub), ← dist_eq_norm]
    exact hdist n

/-- The Picard limit supplies the well-posedness input invoked before
Dunlap–Sørensen `cor:phipmmeasurable`. The Walsh moment inequality gives
weighted bounds for every real moment order r ≥ 2 on each positive finite
time horizon. These are derived here; KS-E43 discusses fourth-moment
domination for the polymer approximation. -/
theorem exists_halfLineMildSolution_picard {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ)
    (hW : IsWhiteNoise P W) (θ : ℝ) (σ : HalfLineSign) :
    ∃ V : halfLineDomain σ → Ω → ℝ,
      IsHalfLineMildSolution P W σ θ V ∧ HasHalfLineSecondMomentBound P σ θ V ∧
      ∀ r : ℝ, 2 ≤ r → ∀ T : ℝ, 0 < T →
        ∃ C : ℝ≥0, ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
          eLpNorm (V p.1) (ENNReal.ofReal r) P ^ 2 ≤
            (C : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * σ.1 * θ * p.1.1.2)) := by
  obtain ⟨J, hJ, U, hU, hseed, hrec⟩ := picard_sequence P W hW θ σ
  obtain ⟨V, hV, htrace, hmoment, hpoint, herror⟩ := picard_limit_estimate P W σ θ J U hU hrec
  -- Fatou's lemma transfers the uniform higher moments to the same limit.
  have hhigher (r : ℝ) (hr : 2 ≤ r) (T : ℝ) (hT : 0 < T) :
      ∃ C : ℝ≥0, ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
        eLpNorm (V p.1) (ENNReal.ofReal r) P ^ 2 ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * σ.1 * θ * p.1.1.2)) := by
    obtain ⟨C, hC⟩ := picard_moment_bound P W hW σ θ J hJ U (hU 0).2.1 hseed hrec r hr T hT
    refine ⟨C, fun p hp => ?_⟩
    let B := (C : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2 * σ.1 * θ * p.1.1.2))
    have hb {a : ℝ≥0∞} : a ≤ B ^ ((2 : ℝ)⁻¹) ↔ a ^ (2 : ℕ) ≤ B := by
      rw [ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2 : ℝ)), ← ENNReal.rpow_natCast]
      norm_num
    apply hb.mp
    exact Lp.eLpNorm_le_of_ae_tendsto
      (.of_forall fun n => hb.mpr (hC n p hp))
      (fun n => ((hU n).1.1.comp measurable_prodMk_right).aestronglyMeasurable)
      (hV.1.comp measurable_prodMk_right).aestronglyMeasurable (hpoint p)
  refine ⟨V, ⟨hV, htrace, J, hJ, fun p => ?_⟩, hmoment, fun r hr T hT => hhigher r hr T hT⟩
  obtain ⟨X, hX⟩ := exists_walshDomain_killedWalshIntegrand P W σ θ V hV hmoment p
  refine ⟨(killedInitialIntegrand_integrableOn_and_integral_le σ θ p).1, X, hX, ?_⟩
  let t := p.1.1.1
  obtain ⟨C, hC, Herr⟩ := herror t p.2.1
  obtain ⟨K, hK, hbound⟩ := killedWalsh_readout_secondMoment_le P W J σ θ t
  choose Y hY hy using fun n => hrec n p
  let A := fun ω => V p.1 ω - (U 0 p.1 ω + J X ω)
  have hcompare (n : ℕ) : (fun ω => |A ω| ^ 2) ≤ᵐ[P]
      fun ω => 2 * (|U (n + 1) p.1 ω - V p.1 ω| ^ 2 + |J (Y n - X) ω| ^ 2) := by
    have hj := Lp.coeFn_sub (J (Y n)) (J X)
    rw [← map_sub] at hj
    filter_upwards [hy n, hj] with ω hω hjω
    have he : A ω = J (Y n - X) ω - (U (n + 1) p.1 ω - V p.1 ω) := by
      dsimp only [A]
      rw [hω, hjω, Pi.sub_apply]
      ring
    simp only [he, sq_abs]
    nlinarith [sq_nonneg ((U (n + 1) p.1 ω - V p.1 ω) + J (Y n - X) ω)]
  have hmajor (n : ℕ) :
      Integrable (fun ω => 2 * (|U (n + 1) p.1 ω - V p.1 ω| ^ 2 + |J (Y n - X) ω| ^ 2)) P ∧
      (∫ ω, 2 * (|U (n + 1) p.1 ω - V p.1 ω| ^ 2 + |J (Y n - X) ω| ^ 2) ∂P) ≤
        (2 * (C + K * (C * (2 * Real.sqrt t))) * Real.exp (2 * σ.1 * θ * p.1.1.2)) *
          (1 / 4 : ℝ) ^ n := by
    let D := fun q ω => U n q ω - V q ω
    let B := C * (1 / 4 : ℝ) ^ n
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hsub : ((((Y n - X : walshDomain P 0 (noiseFiltration P W 0)) :
        Lp ℝ 2 (P.prod Q))) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] killedWalshIntegrand σ D p := by
      have hlin : ((Y n - X : walshDomain P 0 (noiseFiltration P W 0)) : Lp ℝ 2 (P.prod Q)) =
          (Y n : Lp ℝ 2 (P.prod Q)) - (X : Lp ℝ 2 (P.prod Q)) := rfl
      rw [hlin]
      filter_upwards [hY n, hX, Lp.coeFn_sub (Y n : Lp ℝ 2 (P.prod Q)) (X : Lp ℝ 2 (P.prod Q))]
        with z hz hw hzw
      rw [hzw, Pi.sub_apply, hz, hw]
      unfold killedWalshIntegrand
      split_ifs
      · exact (mul_sub _ _ _).symm
      · exact sub_zero _
    obtain ⟨_, hi, hb⟩ := hbound D ((hU n).1.1.sub hV.1) (fun _ => B) measurable_const
      ⟨B, fun _ _ => ⟨hB, le_rfl⟩⟩ (Herr n) p le_rfl (Y n - X) hsub
    simp only [div_eq_mul_inv, integral_const_mul,
      (integrableOn_and_integral_inv_sqrt_gap p.2.1).2] at hb
    obtain ⟨hE, hbE⟩ := Herr (n + 1) p le_rfl
    refine ⟨(hE.add hi).const_mul 2, ?_⟩
    rw [integral_const_mul, integral_add hE hi]
    have hstep : C * (1 / 4 : ℝ) ^ (n + 1) ≤ B := by rw [pow_succ]; nlinarith
    have hsmall := mul_le_mul_of_nonneg_right hstep (Real.exp_pos (2 * σ.1 * θ * p.1.1.2)).le
    dsimp only [B] at hb hsmall
    linarith
  have hmeas (f : halfLineDomain σ → Ω → ℝ) (hf : IsHalfLineField P W σ f) :
      Measurable (f p.1) := hf.1.comp measurable_prodMk_right
  have hA : Measurable A := (hmeas V hV).sub ((hmeas (U 0) (hU 0).1).add (Lp.stronglyMeasurable _).measurable)
  have hai : Integrable (fun ω => |A ω| ^ 2) P := (hmajor 0).1.mono'
    (by simpa only [Real.norm_eq_abs] using (hA.norm.pow_const 2).aestronglyMeasurable)
    ((hcompare 0).mono fun ω h => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (|A ω|))] using h)
  have hfull (n : ℕ) := (integral_mono_ae hai (hmajor n).1 (hcompare n)).trans (hmajor n).2
  have hzero : (∫ ω, |A ω| ^ 2 ∂P) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
          (by norm_num)).const_mul
            (2 * (C + K * (C * (2 * Real.sqrt t))) * Real.exp (2 * σ.1 * θ * p.1.1.2))) hfull
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hai).mp hzero
  filter_upwards [hae] with ω hω
  have hval : A ω = 0 := by simpa using hω
  exact (sub_eq_zero.mp hval).trans (congrArg (· + J X ω) (hseed p ω).2)

end PathLaws.KS

end
