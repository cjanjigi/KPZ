module

public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionExistsAux2
import PathLaws.KolmogorovChentsov.Metric
import PathLaws.KolmogorovChentsov.Modification
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Noise.FiltrationCompatible
import GreensCDRP.Walsh.IntegralExistsUnique
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

local notation "Q" => (volume : Measure (ℝ × ℝ))

-- One iteration with the same Walsh integral and the same deterministic seed.
private theorem picard_step {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ) (hW : IsWhiteNoise P W)
    (σ : HalfLineSign) (θ : ℝ)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (seed U : halfLineDomain σ → Ω → ℝ)
    (hseed : IsHalfLineField P W σ seed) (hseedM : HasHalfLineSecondMomentBound P σ θ seed)
    (hseedTraces : HasHalfLineTraces σ θ seed)
    (hU : IsHalfLineField P W σ U) (hUM : HasHalfLineSecondMomentBound P σ θ U) :
    ∃ V : halfLineDomain σ → Ω → ℝ,
      IsHalfLineField P W σ V ∧ HasHalfLineSecondMomentBound P σ θ V ∧
      HasHalfLineTraces σ θ V ∧ ∀ p : halfLineInterior σ,
        ∃ X : walshDomain P 0 (noiseFiltration P W 0),
          ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q]
            killedWalshIntegrand σ U p ∧
          V p.1 =ᵐ[P] fun ω => seed p.1 ω + J X ω := by
  classical
  obtain ⟨X, hXm, hX⟩ := exists_stronglyMeasurable_killedWalshIntegrand P W σ θ U hU hUM
  obtain ⟨read, hread, hreadP⟩ :=
    exists_jointlyMeasurable_killedWalshReadout P W hW J hJ σ U X hXm hX
  let S : Set (halfLineDomain σ) := {p | 0 < p.1.1 ∧ 0 < σ.1 * p.1.2}
  let D := fun p : halfLineDomain σ => fun ω : Ω =>
    if h : p ∈ S then read (ω, ⟨p, h⟩) else 0
  have hS : MeasurableSet S :=
    (measurableSet_Ioi.preimage (measurable_fst.comp measurable_subtype_coe)).inter
      (measurableSet_Ioi.preimage (measurable_const.mul (measurable_snd.comp measurable_subtype_coe)))
  have hDm : Measurable (fun z : Ω × halfLineDomain σ => D z.2 z.1) := by
    let A : Set (Ω × halfLineDomain σ) := Prod.snd ⁻¹' S
    have hm : Measurable (fun z : A => read (z.1.1, ⟨z.1.2, z.2⟩)) :=
      hread.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk))
    simpa only [A, D, mem_preimage, Subtype.coe_mk] using
      hm.dite (g := fun _ => (0 : ℝ)) measurable_const (hS.preimage measurable_snd)
  have hDa (p : halfLineDomain σ) :
      Measurable[noiseFiltration P W 0 p.1.1 p.2.1] (D p) := by
    by_cases hp : p ∈ S
    · simpa only [D, dite_eq_left hp] using (hreadP ⟨p, hp⟩).1
    · simp only [D, dite_eq_right hp, measurable_const]
  have hDe (p : halfLineInterior σ) : D p.1 =ᵐ[P] (J (X p) : Ω → ℝ) := by
    simpa only [D, dite_eq_left (show p.1 ∈ S from p.2)] using (hreadP p).2
  let V := fun p ω => seed p ω + D p ω
  refine ⟨V, ⟨hseed.1.add hDm, fun p => (hseed.2 p).add (hDa p)⟩, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨C, hC⟩ := hseedM T hT
    obtain ⟨B, hB⟩ := hUM T hT
    obtain ⟨K, hK, hconv⟩ := killedWalsh_readout_secondMoment_le P W J σ θ T
    refine ⟨2 * (C + 2 * max B 0 * K * Real.sqrt T), ?_⟩
    intro p hp
    obtain ⟨hsI, hsB⟩ := hC p hp
    obtain ⟨_, hdI, hdB⟩ := hconv U hU.1 (fun _ => max B 0) measurable_const
      ⟨max B 0, fun _ _ => ⟨le_max_right _ _, le_rfl⟩⟩ (fun q hq =>
        ⟨(hB q hq).1, (hB q hq).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩) p hp (X p) (hX p)
    simp only [div_eq_mul_inv, integral_const_mul,
      (integrableOn_and_integral_inv_sqrt_gap p.2.1).2] at hdB
    have he : (fun ω => |D p.1 ω| ^ 2) =ᵐ[P] (fun ω => |J (X p) ω| ^ 2) :=
      (hDe p).mono fun ω h => congrArg (fun v : ℝ => |v| ^ 2) h
    have hi : Integrable (fun ω => |D p.1 ω| ^ 2) P := hdI.congr he.symm
    have hbound (ω : Ω) : |V p.1 ω| ^ 2 ≤ 2 * (|seed p.1 ω| ^ 2 + |D p.1 ω| ^ 2) := by
      simp only [V, sq_abs]
      nlinarith [sq_nonneg (seed p.1 ω - D p.1 ω)]
    have hmajor := (hsI.add hi).const_mul (2 : ℝ)
    have hVm : Measurable (V p.1) :=
      ((hseed.2 p.1).add (hDa p.1)).mono (GreensCDRP.noiseFiltration_le P W hW.1 0 p.1.1.1 p.1.2.1) le_rfl
    have hsq : Measurable (fun ω => |V p.1 ω| ^ 2) := by
      simpa only [Real.norm_eq_abs] using hVm.norm.pow_const 2
    have hVi : Integrable (fun ω => |V p.1 ω| ^ 2) P :=
      hmajor.mono' hsq.aestronglyMeasurable
        (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (|V p.1 ω|)), Pi.add_apply] using hbound ω)
    refine ⟨hVi, (integral_mono hVi hmajor hbound).trans ?_⟩
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add hsI hi, integral_congr_ae he]
    have hcoef : 0 ≤ 2 * max B 0 * K * Real.exp (2 * σ.1 * θ * p.1.1.2) :=
      by positivity
    have hroot := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) hcoef
    linarith [hsB, hdB, hroot]
  · intro p ω
    constructor
    · intro ht
      have hn : p ∉ S := fun h => h.1.ne' ht
      simp only [V, D, dite_eq_right hn, add_zero, (hseedTraces p ω).1 ht]
    · intro hx
      have hn : p ∉ S := fun h => h.2.ne' (by rw [hx, mul_zero])
      simp only [V, D, dite_eq_right hn, add_zero, (hseedTraces p ω).2 hx]
  · intro p
    exact ⟨X p, hX p, (Filter.EventuallyEq.rfl.add (hDe p))⟩

/-- The Picard iteration for the existence input of Dunlap–Sørensen
`cor:phipmmeasurable` uses one Walsh operator and preserves both traces. -/
theorem picard_sequence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ) (hW : IsWhiteNoise P W)
    (θ : ℝ) (σ : HalfLineSign) :
    ∃ J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P,
      IsWalshIntegral P W 0 (noiseFiltration P W 0) J ∧
      ∃ U : ℕ → halfLineDomain σ → Ω → ℝ,
        (∀ n, IsHalfLineField P W σ (U n) ∧ HasHalfLineSecondMomentBound P σ θ (U n) ∧
          HasHalfLineTraces σ θ (U n)) ∧
        (∀ (p : halfLineInterior σ) (ω : Ω),
          IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} ∧
            U 0 p.1 ω = ∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y) ∧
        ∀ (n : ℕ) (p : halfLineInterior σ),
          ∃ X : walshDomain P 0 (noiseFiltration P W 0),
            ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q]
              killedWalshIntegrand σ (U n) p ∧
            U (n + 1) p.1 =ᵐ[P] fun ω => U 0 p.1 ω + J X ω := by
  obtain ⟨J, hJ, _⟩ := existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW 0 _
    (isNoiseCompatible_noiseFiltration_of_isWhiteNoise Ω P W hW 0)
  obtain ⟨seed, hseed, hseedM, hseedTraces, hseedEq⟩ := exists_halfLinePicardInitial P W σ θ
  let Field := {V : halfLineDomain σ → Ω → ℝ // IsHalfLineField P W σ V ∧
    HasHalfLineSecondMomentBound P σ θ V ∧ HasHalfLineTraces σ θ V}
  have hstep (F : Field) := picard_step P W hW σ θ J hJ seed F.1
    hseed hseedM hseedTraces F.2.1 F.2.2.1
  choose next hfield hm htr hconv using hstep
  let step (F : Field) : Field := ⟨next F, hfield F, hm F, htr F⟩
  let U (n : ℕ) : Field := Nat.rec ⟨seed, hseed, hseedM, hseedTraces⟩ (fun _ F => step F) n
  exact ⟨J, hJ, fun n => (U n).1, fun n => (U n).2, hseedEq, fun n => hconv (U n)⟩

/-- An exponential time weight makes the Volterra majorant in KS-E43 for
Dunlap–Sørensen `eq:secondmomentintegrals` contractive. -/
theorem exists_exp_time_contraction (K : ℝ) (hK : 0 < K) :
    ∃ rate > (0 : ℝ), ∀ (t : ℝ), 0 < t → ∀ D ≥ (0 : ℝ),
      IntegrableOn (fun s => D * Real.exp (rate * s) / Real.sqrt (t - s)) (Ioo 0 t) ∧
      K * (∫ s in Ioo 0 t, D * Real.exp (rate * s) / Real.sqrt (t - s)) ≤
        (D / 4) * Real.exp (rate * t) := by
  let d := 4 * K * Real.sqrt Real.pi
  have hd : 0 < d := by dsimp only [d]; positivity
  let rate := d ^ 2
  have hrate : 0 < rate := sq_pos_of_pos hd
  refine ⟨rate, hrate, fun t ht D hD => ?_⟩
  let F := fun r : ℝ => r ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(rate * r))
  have hF : IntegrableOn F (Ioi 0) := by
    have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1 / 2 : ℝ) - 1)
      (by norm_num) (by norm_num) hrate
    simpa only [Real.rpow_one, neg_mul] using hi
  have hpre : (fun s => t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext s
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left t
  have hemb := (MeasurableEquiv.subLeft t).measurableEmbedding
  have hsub := hmp.integrableOn_comp_preimage hemb (f := F) (s := Ioo 0 t)
  have hfT : IntegrableOn F (Ioo 0 t) := hF.mono_set Ioo_subset_Ioi_self
  rw [hpre] at hsub
  have heq : (fun s => D * Real.exp (rate * t) * F (t - s)) =ᵐ[volume.restrict (Ioo 0 t)]
      (fun s => D * Real.exp (rate * s) / Real.sqrt (t - s)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    have hgap : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    have he : rate * s = rate * t + -(rate * (t - s)) := by ring
    dsimp only [F]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hgap,
      ← Real.sqrt_eq_rpow, he, Real.exp_add, div_eq_mul_inv]
    ring
  refine ⟨((hsub.mpr hfT).const_mul _).congr heq, ?_⟩
  have hchange := hmp.setIntegral_preimage_emb hemb F (Ioo 0 t)
  rw [hpre] at hchange
  rw [integral_congr_ae heq.symm, integral_const_mul, hchange]
  have hle : (∫ r in Ioo 0 t, F r) ≤ ∫ r in Ioi 0, F r :=
    setIntegral_mono_set hF (ae_restrict_mem (μ := volume) measurableSet_Ioi |>.mono fun r hr => by
      have hr' : 0 < r := hr
      change 0 ≤ r ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(rate * r))
      positivity) (ae_of_all _ fun _ h => Ioo_subset_Ioi_self h)
  have hmass : (∫ r in Ioi 0, F r) = Real.sqrt Real.pi / d := by
    dsimp only [F]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hrate, Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)), Real.sqrt_one,
      show Real.sqrt rate = d from Real.sqrt_sq hd.le]
    ring
  calc
    _ ≤ K * (D * Real.exp (rate * t) * (∫ r in Ioi 0, F r)) := by gcongr
    _ = _ := by
      rw [hmass]
      dsimp only [d]
      have hp := (Real.sqrt_pos.2 Real.pi_pos).ne'
      field_simp

/-- The Walsh isometry from Dunlap–Sørensen `eq:secondmomentintegrals`
and the exponential time weight give geometric decay of Picard differences. -/
theorem picard_difference_estimate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ) (σ : HalfLineSign) (θ T : ℝ)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (U : ℕ → halfLineDomain σ → Ω → ℝ)
    (hU : ∀ n, IsHalfLineField P W σ (U n) ∧ HasHalfLineSecondMomentBound P σ θ (U n))
    (hconv : ∀ (n : ℕ) (p : halfLineInterior σ),
      ∃ X : walshDomain P 0 (noiseFiltration P W 0),
        ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q]
          killedWalshIntegrand σ (U n) p ∧
        U (n + 1) p.1 =ᵐ[P] fun ω => U 0 p.1 ω + J X ω)
    (hT : 0 < T) :
    ∃ D ≥ (0 : ℝ), ∃ rate > (0 : ℝ), ∀ (n : ℕ) (p : halfLineInterior σ), p.1.1.1 ≤ T →
      Integrable (fun ω => |U (n + 1) p.1 ω - U n p.1 ω| ^ 2) P ∧
      (∫ ω, |U (n + 1) p.1 ω - U n p.1 ω| ^ 2 ∂P) ≤
        (D * (1 / 4 : ℝ) ^ n * Real.exp (rate * p.1.1.1)) * Real.exp (2 * σ.1 * θ * p.1.1.2) := by
  obtain ⟨K, hK, hW⟩ := killedWalsh_readout_secondMoment_le P W J σ θ T
  obtain ⟨rate, hrate, hcontract⟩ := exists_exp_time_contraction K hK
  obtain ⟨C₀, hC₀⟩ := (hU 0).2 T hT
  obtain ⟨C₁, hC₁⟩ := (hU 1).2 T hT
  let D := 2 * (max C₀ 0 + max C₁ 0)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D, hD, rate, hrate, ?_⟩
  intro n
  induction n with
  | zero =>
    intro p hp
    obtain ⟨hi₀, hb₀⟩ := hC₀ p hp
    obtain ⟨hi₁, hb₁⟩ := hC₁ p hp
    have hm (n : ℕ) : Measurable (U n p.1) :=
      (hU n).1.1.comp measurable_prodMk_right
    have hdom (ω : Ω) : |U 1 p.1 ω - U 0 p.1 ω| ^ 2 ≤
        2 * (|U 0 p.1 ω| ^ 2 + |U 1 p.1 ω| ^ 2) := by
      simp only [sq_abs]
      nlinarith [sq_nonneg (U 0 p.1 ω + U 1 p.1 ω)]
    have hmajor : Integrable (fun ω => 2 * (|U 0 p.1 ω| ^ 2 + |U 1 p.1 ω| ^ 2)) P :=
      (hi₀.add hi₁).const_mul _
    have hmeas : Measurable (fun ω => |U 1 p.1 ω - U 0 p.1 ω| ^ 2) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hm 1).sub (hm 0)).norm.pow_const 2
    have hi := hmajor.mono' hmeas.aestronglyMeasurable (.of_forall fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (|U 1 p.1 ω - U 0 p.1 ω|))] using hdom ω)
    refine ⟨hi, (integral_mono hi hmajor hdom).trans ?_⟩
    rw [integral_const_mul, integral_add hi₀ hi₁, pow_zero, mul_one]
    have hexp := Real.one_le_exp (mul_nonneg hrate.le p.2.1.le)
    calc
      _ ≤ D * Real.exp (2 * σ.1 * θ * p.1.1.2) := by
        dsimp only [D]
        nlinarith [mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.exp_pos (2 * σ.1 * θ * p.1.1.2)).le,
          mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (Real.exp_pos (2 * σ.1 * θ * p.1.1.2)).le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD hexp) (Real.exp_pos _).le
  | succ n ih =>
    intro p hp
    let V := fun q ω => U (n + 1) q ω - U n q ω
    obtain ⟨X, hX, hstep⟩ := hconv n p
    obtain ⟨X', hX', hstep'⟩ := hconv (n + 1) p
    have hlin : ((X' - X : walshDomain P 0 (noiseFiltration P W 0)) :
        Lp ℝ 2 (P.prod Q)) = (X' : Lp ℝ 2 (P.prod Q)) - (X : Lp ℝ 2 (P.prod Q)) := rfl
    have hdiff : (((X' - X : walshDomain P 0 (noiseFiltration P W 0)) :
        Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] killedWalshIntegrand σ V p := by
      rw [hlin]
      filter_upwards [hX', hX, Lp.coeFn_sub (X' : Lp ℝ 2 (P.prod Q)) (X : Lp ℝ 2 (P.prod Q))]
        with z hz' hz hsub
      rw [hsub, Pi.sub_apply, hz', hz]
      unfold killedWalshIntegrand
      split_ifs with hg
      · exact (mul_sub _ _ _).symm
      · exact sub_zero _
    have hread : (fun ω => |U (n + 1 + 1) p.1 ω - U (n + 1) p.1 ω| ^ 2) =ᵐ[P]
        fun ω => |J (X' - X) ω| ^ 2 := by
      have hJ := Lp.coeFn_sub (J X') (J X)
      rw [← map_sub] at hJ
      filter_upwards [hstep', hstep, hJ] with ω hω' hω hsub
      rw [hω', hω, hsub, Pi.sub_apply, add_sub_add_left_eq_sub]
    let c := D * (1 / 4 : ℝ) ^ n
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    let b := fun s : ℝ => c * Real.exp (rate * s)
    have hB : ∃ C : ℝ, ∀ s ∈ Ioc 0 T, 0 ≤ b s ∧ b s ≤ C := by
      refine ⟨b T, fun s hs => ⟨by dsimp only [b]; positivity, ?_⟩⟩
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hrate.le)) hc
    obtain ⟨_, hi, hb⟩ := hW V ((hU (n + 1)).1.1.sub (hU n).1.1) b
      (by dsimp only [b]; fun_prop) hB ih p hp (X' - X) hdiff
    refine ⟨hi.congr hread.symm, ?_⟩
    rw [integral_congr_ae hread]
    calc
      _ ≤ K * Real.exp (2 * σ.1 * θ * p.1.1.2) *
          (∫ s in Ioo 0 p.1.1.1, b s / Real.sqrt (p.1.1.1 - s)) := hb
      _ = (K * (∫ s in Ioo 0 p.1.1.1, b s / Real.sqrt (p.1.1.1 - s))) *
            Real.exp (2 * σ.1 * θ * p.1.1.2) := by ring
      _ ≤ (c / 4 * Real.exp (rate * p.1.1.1)) * Real.exp (2 * σ.1 * θ * p.1.1.2) :=
        mul_le_mul_of_nonneg_right (hcontract p.1.1.1 p.2.1 c hc).2 (Real.exp_pos _).le
      _ = _ := by simp only [c, pow_succ]; ring

private theorem pair_window_coveringNumber_le {S : Type*} [MetricSpace S]
    (f : S → ℝ × ℝ) (hf : Isometry f) (R : ℝ) (hR : 0 < R)
    (hbox : ∀ u, |(f u).1| ≤ R ∧ |(f u).2| ≤ R) :
    TotallyBounded (univ : Set S) ∧
      ∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (univ : Set S) →
        (Metric.coveringNumber η (univ : Set S) : ℝ≥0∞) ≤
          ENNReal.ofReal ((4 * R) ^ 2 * (η : ℝ) ^ (-2 : ℝ)) := by
  classical
  have hsub : f '' univ ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    rintro _ ⟨u, _, rfl⟩
    exact ⟨abs_le.mp (hbox u).1, abs_le.mp (hbox u).2⟩
  refine ⟨(totallyBounded_image_iff hf.isUniformInducing).mp
    ((isCompact_Icc.prod isCompact_Icc).totallyBounded.subset hsub), ?_⟩
  intro η hη hsmall
  have he : 0 < (η : ℝ) := hη
  have hd : Metric.diam (univ : Set S) ≤ 2 * R := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro u _ v _
    rw [← hf.dist_eq, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    constructor
    · have hh := abs_sub_le (f u).1 0 (f v).1
      simp only [sub_zero, zero_sub, abs_neg] at hh
      linarith [hh, (hbox u).1, (hbox v).1]
    · have hh := abs_sub_le (f u).2 0 (f v).2
      simp only [sub_zero, zero_sub, abs_neg] at hh
      linarith [hh, (hbox u).2, (hbox v).2]
  by_cases hS : Nonempty S
  · let := hS
    let N := ⌊2 * R / (η : ℝ)⌋₊
    let bin (x : ℝ) (hx : |x| ≤ R) : Fin (N + 1) :=
      ⟨⌊(x + R) / (η : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
        ((div_le_div_iff_of_pos_right he).mpr (by linarith [(abs_le.mp hx).2])))⟩
    let key : S → Fin (N + 1) × Fin (N + 1) := fun u =>
      (bin (f u).1 (hbox u).1, bin (f u).2 (hbox u).2)
    have hbin (x y : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R)
        (h : bin x hx = bin y hy) : |x - y| ≤ (η : ℝ) := by
      have hb := congrArg Fin.val h
      change ⌊(x + R) / (η : ℝ)⌋₊ = ⌊(y + R) / (η : ℝ)⌋₊ at hb
      have h₁ := (le_div_iff₀ he).mp (Nat.floor_le
        (div_nonneg (by linarith [(abs_le.mp hx).1]) he.le : 0 ≤ (x + R) / (η : ℝ)))
      have h₂ := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one ((x + R) / (η : ℝ)))
      have h₃ := (le_div_iff₀ he).mp (Nat.floor_le
        (div_nonneg (by linarith [(abs_le.mp hy).1]) he.le : 0 ≤ (y + R) / (η : ℝ)))
      have h₄ := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one ((y + R) / (η : ℝ)))
      rw [hb] at h₁ h₂
      exact abs_le.mpr ⟨by nlinarith only [h₁, h₂, h₃, h₄], by nlinarith only [h₁, h₂, h₃, h₄]⟩
    have hrep (i : Fin (N + 1) × Fin (N + 1)) : ∃ v, (∃ u, key u = i) → key v = i := by
      by_cases h : ∃ u, key u = i
      · obtain ⟨v, hv⟩ := h
        exact ⟨v, fun _ => hv⟩
      · exact ⟨Classical.arbitrary S, fun hu => (h hu).elim⟩
    choose rep hrep using hrep
    let C : Finset S := Finset.univ.image rep
    have hc : Metric.IsCover η (univ : Set S) (C : Set S) := by
      intro u _
      let v := rep (key u)
      refine ⟨v, Finset.mem_image.mpr ⟨key u, Finset.mem_univ _, rfl⟩, ?_⟩
      have h := hrep (key u) ⟨u, rfl⟩
      have hdist : dist v u ≤ (η : ℝ) := by
        rw [← hf.dist_eq, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨hbin _ _ (hbox v).1 (hbox u).1 (congrArg Prod.fst h),
          hbin _ _ (hbox v).2 (hbox u).2 (congrArg Prod.snd h)⟩
      change edist u v ≤ (η : ℝ≥0∞)
      simpa only [ENNReal.ofReal_coe_nnreal] using (edist_le_ofReal he.le).mpr (by rwa [dist_comm])
    have hcard : C.card ≤ (N + 1) ^ 2 := by
      refine Finset.card_image_le.trans ?_
      simp [pow_two]
    have hn : (N : ℝ) ≤ 2 * R / (η : ℝ) := Nat.floor_le (by positivity)
    have hratio : 1 ≤ 2 * R / (η : ℝ) :=
      (le_div_iff₀ he).mpr (by simpa using hsmall.trans hd)
    have hbound : ((N : ℝ) + 1) ^ 2 ≤ (4 * R) ^ 2 * (η : ℝ) ^ (-2 : ℝ) := by
      calc
        _ ≤ (4 * R / (η : ℝ)) ^ 2 := by
          gcongr
          rw [show 4 * R / (η : ℝ) = 2 * (2 * R / (η : ℝ)) by ring]
          linarith
        _ = _ := by rw [div_pow, Real.rpow_neg he.le, Real.rpow_two, div_eq_mul_inv]
    have hcount := hc.coveringNumber_le_encard (subset_univ _)
    rw [Set.encard_coe_eq_coe_finsetCard] at hcount
    calc
      _ ≤ (((N + 1) ^ 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast hcount.trans (by exact_mod_cast hcard)
      _ = ENNReal.ofReal (((N + 1) ^ 2 : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by exact_mod_cast hbound)
  · have hu : (univ : Set S) = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun u _ => hS ⟨u⟩)
    simp [hu]

/-- For the well-posedness input invoked before Dunlap–Sørensen
`cor:phipmmeasurable`, this formalization proves continuity by applying
`PathLaws.kolmogorov_chentsov_metric` on bounded space–time windows and
identifying the continuous versions on overlaps. -/
theorem exists_halfLine_continuous_modification_of_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (σ : HalfLineSign) (X : halfLineDomain σ → Ω → ℝ)
    (hX : ∀ p, Measurable (X p))
    (hmom : ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 < A ∧
      ∀ p q, |p.1.1| ≤ R → |p.1.2| ≤ R → |q.1.1| ≤ R → |q.1.2| ≤ R →
        (∫⁻ ω, ENNReal.ofReal (dist (X p ω) (X q ω) ^ (64 : ℝ)) ∂P) ≤
          ENNReal.ofReal (A * dist p q ^ (4 : ℝ))) :
    ∃ Y : halfLineDomain σ → Ω → ℝ,
      Measurable (fun z : Ω × halfLineDomain σ => Y z.2 z.1) ∧
      (∀ p, Y p =ᵐ[P] X p) ∧ ∀ᵐ ω ∂P, Continuous (fun p => Y p ω) := by
  classical
  let R (n : ℕ) : ℝ := n + 1
  let S (n : ℕ) : Set (halfLineDomain σ) := {p | |p.1.1| < R n ∧ |p.1.2| < R n}
  have hS (n) : IsOpen (S n) :=
    (isOpen_lt (f := fun p : halfLineDomain σ => |p.1.1|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun p : halfLineDomain σ => |p.1.2|) (by fun_prop) continuous_const)
  have hcover (p : halfLineDomain σ) : ∃ n, p ∈ S n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max |p.1.1| |p.1.2|)
    exact ⟨n, (le_max_left _ _).trans_lt (by dsimp [R]; linarith),
      (le_max_right _ _).trans_lt (by dsimp [R]; linarith)⟩
  have hmono : Monotone S := fun n m hnm p hp =>
    ⟨hp.1.trans_le (by dsimp [R]; exact_mod_cast Nat.add_le_add_right hnm 1),
      hp.2.trans_le (by dsimp [R]; exact_mod_cast Nat.add_le_add_right hnm 1)⟩
  have hlocal (n : ℕ) : ∃ Y : S n → Ω → ℝ, (∀ u, Measurable (Y u)) ∧
      (∀ u, Y u =ᵐ[P] X u.1) ∧ ∀ ω, Continuous (fun u => Y u ω) := by
    have hR : 0 < R n := by dsimp [R]; positivity
    obtain ⟨hTB, hcov⟩ := pair_window_coveringNumber_le
      (fun p : S n => p.1.1) (by intro _ _; rfl) (R n) hR (fun p => ⟨p.2.1.le, p.2.2.le⟩)
    obtain ⟨A, hA, hK⟩ := hmom (R n) hR
    obtain ⟨_, hkc⟩ := PathLaws.kolmogorov_chentsov_metric ((4 * R n) ^ 2) 2 64 4
      (by positivity) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨Y, hYm, hYe, hYh, _⟩ := hkc (S n) hTB hcov ℝ Ω P
      (fun u => X u.1) (fun u => hX u.1) A hA
      (fun u v => hK u.1 v.1 u.2.1.le u.2.2.le v.2.1.le v.2.2.le)
    refine ⟨Y, hYm, hYe, fun ω => ?_⟩
    obtain ⟨K, hK⟩ := hYh ω (1 / 64) (by constructor <;> norm_num)
    exact (PathLaws.uniformContinuous_of_dist_le_mul_rpow (by norm_num : 0 < (1 / 64 : ℝ)) hK).continuous
  choose Y hYm hYe hYc using hlocal
  -- Equality on a countable dense subset identifies both versions on the entire overlap.
  have hagree (n m : ℕ) : ∀ᵐ ω ∂P, ∀ (p : halfLineDomain σ) (hn : p ∈ S n) (hm : p ∈ S m),
      Y n ⟨p, hn⟩ ω = Y m ⟨p, hm⟩ ω := by
    let Z := ↑(S n ∩ S m)
    let i (z : Z) : S n := ⟨z.1, z.2.1⟩
    let j (z : Z) : S m := ⟨z.1, z.2.2⟩
    obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense Z
    have he := (ae_ball_iff hD).mpr (fun z _ => (hYe n (i z)).trans (hYe m (j z)).symm)
    filter_upwards [he] with ω hω p hn hm
    exact (show EqOn (fun z : Z => Y n (i z) ω) (fun z => Y m (j z) ω) D from hω).closure
      ((hYc n ω).comp (by fun_prop)) ((hYc m ω).comp (by fun_prop)) (hd ⟨p, hn, hm⟩)
  let V (n : ℕ) (p : halfLineDomain σ) (ω : Ω) := if hp : p ∈ S n then Y n ⟨p, hp⟩ ω else 0
  let F (p : halfLineDomain σ) (ω : Ω) := limsup (fun n => V n p ω) atTop
  have hVm (n) : Measurable (fun z : Ω × halfLineDomain σ => V n z.2 z.1) := by
    have hm : Measurable (fun z : Ω × S n => Y n z.2 z.1) :=
      (measurable_uncurry_of_continuous_of_measurable (hYc n) (hYm n)).comp measurable_swap
    have hc : Measurable (fun z : Prod.snd ⁻¹' S n => Y n ⟨z.1.2, z.2⟩ z.1.1) :=
      hm.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk))
    dsimp only [V]
    simpa only [mem_preimage, Subtype.coe_mk] using
      hc.dite (g := fun _ => (0 : ℝ)) measurable_const ((hS n).measurableSet.preimage measurable_snd)
  have hF (ω : Ω) (he : ∀ n m p (hn : p ∈ S n) (hm : p ∈ S m),
      Y n ⟨p, hn⟩ ω = Y m ⟨p, hm⟩ ω) (n p) (hp : p ∈ S n) :
      F p ω = Y n ⟨p, hp⟩ ω := by
    have ht : Tendsto (fun m => V m p ω) atTop (𝓝 (Y n ⟨p, hp⟩ ω)) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
      dsimp only [V]
      rw [dite_eq_left (hmono hm hp)]
      exact he n m p hp (hmono hm hp)
    exact ht.limsup_eq
  have hAe := ae_all_iff.mpr fun n => ae_all_iff.mpr (hagree n)
  refine ⟨F, Measurable.limsup hVm, fun p => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hcover p
    filter_upwards [hAe, hYe n ⟨p, hn⟩] with ω he hpoint
    exact (hF ω he n p hn).trans hpoint
  · filter_upwards [hAe] with ω he
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨n, hn⟩ := hcover p
    have hcont : ContinuousOn (fun p => F p ω) (S n) :=
      continuousOn_iff_continuous_domRestrict.mpr ((hYc n ω).congr fun u => (hF ω he n u.1 u.2).symm)
    exact (hcont p hn).continuousAt ((hS n).mem_nhds hn)

end PathLaws.KS

end
