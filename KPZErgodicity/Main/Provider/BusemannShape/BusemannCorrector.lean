module

public import KPZErgodicity.Frozen.Main.Busemann.BusemannEternalDomain
public import KPZErgodicity.Frozen.Main.BusemannShape.BusemannCorrector
public import KPZErgodicity.Frozen.Main.BusemannShape.IsHopfColeCorrector
public import KPZErgodicity.Frozen.Main.BusemannShape.CorrectorCompactError
public import KPZErgodicity.Frozen.Main.CocycleShape.CocycleExpandingBoxError
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Main.Provider.Busemann.BusemannEternalDomainAe
public import KPZErgodicity.Main.Provider.BusemannShape.BusemannShape
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The recovery part of `rem:corrector` follows from the eternal-domain
property `SHE` at the signed slope `-p`. -/
theorem busemann_corrector_recovery_of_eternal_domain
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle) (p : ℝ)
    (heq : -p ∈ equalSignDomain b) (h : b ∈ busemannEternalDomain z) :
    is_hopf_cole_corrector z p (busemannCorrector b p heq) := by
  intro s t y hst
  -- The exponential in the corrector formula is the eternal profile.
  convert h.2 (-p) .minus s t y hst using 1 <;>
    simp only [busemannCorrector, ContinuousMap.coe_mk, unsignedBusemann] <;>
    congr 2 <;> ring_nf

private theorem corrector_compact_limit (b : SignedCocycle) (p : ℝ)
    (heq : -p ∈ equalSignDomain b)
    (hs : ∀ C : ℝ, 0 < C → Tendsto (cocycleExpandingBoxError
      (unsignedBusemann b ⟨-p, heq⟩) (-p) C) atTop (𝓝 0))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    Tendsto (correctorCompactError (busemannCorrector b p heq) K)
      (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) := by
  -- Bound both coordinates of the compact set by one positive constant.
  obtain ⟨C, hC, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hinv : Tendsto (fun ε : Set.Ioi (0 : ℝ) => ε.1⁻¹)
      (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_comap
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  let r : ℝ≥0∞ := min η 1
  have hrpos : 0 < r := lt_min hη zero_lt_one
  have hrfinite : r ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right η 1) ENNReal.one_lt_top)
  have hr : 0 < r.toReal := ENNReal.toReal_pos hrpos.ne' hrfinite
  have hsmall := (ENNReal.tendsto_nhds_zero.mp (hs C hC))
    (ENNReal.ofReal (r.toReal / 3)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  have hlarge := hinv.eventually (eventually_ge_atTop (max 1 (N : ℝ)))
  filter_upwards [hlarge] with ε hε
  let a : ℝ := ε.1⁻¹
  have ha1 : 1 ≤ a := (le_max_left _ _).trans hε
  have haN : (N : ℝ) ≤ a := (le_max_right _ _).trans hε
  -- Choose an integer box radius between the inverse scale and three times it.
  let n : ℕ+ := ⟨Nat.ceil a + 1, by omega⟩
  have hnlo : a ≤ (n : ℝ) := by
    have h := Nat.le_ceil a
    dsimp [n]
    push_cast
    linarith
  have hnhi : (n : ℝ) ≤ 3 * a := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ a by linarith)
    dsimp [n]
    push_cast
    linarith
  have hNle : N ≤ n := by exact_mod_cast haN.trans hnlo
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hshape := hN n hNle
  unfold correctorCompactError
  apply iSup_le
  intro q
  have hq : ‖q.1‖ ≤ C := hbound q.1 q.2
  have hq1 : |q.1.1| ≤ C := by
    have h : |q.1.1| ≤ ‖q.1‖ := by simpa only [Real.norm_eq_abs] using (norm_fst_le q.1)
    exact h.trans hq
  have hq2 : |q.1.2| ≤ C := by
    have h : |q.1.2| ≤ ‖q.1‖ := by simpa only [Real.norm_eq_abs] using (norm_snd_le q.1)
    exact h.trans hq
  have hbox : ((0, 0), (q.1.1 / ε.1, q.1.2 / ε.1)) ∈ cocycleExpandingBox C n := by
    change |(0 : ℝ)| ≤ C * (n : ℝ) ∧ |(0 : ℝ)| ≤ C * (n : ℝ) ∧
      |q.1.1 / ε.1| ≤ C * (n : ℝ) ∧ |q.1.2 / ε.1| ≤ C * (n : ℝ)
    simp only [abs_zero, abs_div, abs_of_pos ε.2]
    have hca : C * a ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_left hnlo hC.le
    have h1 := mul_le_mul_of_nonneg_right hq1 (inv_nonneg.mpr ε.2.le)
    have h2 := mul_le_mul_of_nonneg_right hq2 (inv_nonneg.mpr ε.2.le)
    dsimp [a] at hca
    constructor <;> [positivity; constructor] <;> [positivity; constructor] <;>
      rw [div_eq_mul_inv] <;> linarith
  -- The shape supremum bounds the error at each rescaled point of K.
  have hsup := le_iSup (fun x : ↥(cocycleExpandingBox C n) =>
    ENNReal.ofReal |cocycleShapeError (unsignedBusemann b ⟨-p, heq⟩) (-p) x.1|)
      ⟨_, hbox⟩
  have hnorm : ENNReal.ofReal ((n : ℝ)⁻¹ *
      |cocycleShapeError (unsignedBusemann b ⟨-p, heq⟩) (-p)
        ((0, 0), (q.1.1 / ε.1, q.1.2 / ε.1))|) ≤ ENNReal.ofReal (r.toReal / 3) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    have hm : ENNReal.ofReal ((n : ℝ)⁻¹) *
        ENNReal.ofReal |cocycleShapeError (unsignedBusemann b ⟨-p, heq⟩) (-p)
          ((0, 0), (q.1.1 / ε.1, q.1.2 / ε.1))| ≤
        cocycleExpandingBoxError (unsignedBusemann b ⟨-p, heq⟩) (-p) C n := by
      simpa only [cocycleExpandingBoxError, mul_comm] using
        mul_le_mul_left hsup (ENNReal.ofReal ((n : ℝ)⁻¹))
    exact hm.trans hshape
  have hreal := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ r.toReal / 3 by positivity)).mp hnorm
  have hreal' : |cocycleShapeError (unsignedBusemann b ⟨-p, heq⟩) (-p)
      ((0, 0), (q.1.1 / ε.1, q.1.2 / ε.1))| ≤ (r.toReal / 3) * n := by
    have h := mul_le_mul_of_nonneg_left hreal hnpos.le
    convert h using 1 <;> field_simp
  have hεa : ε.1 * a = 1 := by dsimp [a]; exact mul_inv_cancel₀ ε.2.ne'
  have hεn : ε.1 * (n : ℝ) ≤ 3 := by
    have h := mul_le_mul_of_nonneg_left hnhi ε.2.le
    nlinarith
  -- The corrector is minus the centered cocycle error at the origin.
  have hid : busemannCorrector b p heq (q.1.1 / ε.1, q.1.2 / ε.1) =
      -cocycleShapeError (unsignedBusemann b ⟨-p, heq⟩) (-p)
        ((0, 0), (q.1.1 / ε.1, q.1.2 / ε.1)) := by
    simp only [busemannCorrector, ContinuousMap.coe_mk, cocycleShapeError,
      cocycleTimeSlope, sub_zero]
    ring
  calc
    ENNReal.ofReal |ε.1 * busemannCorrector b p heq (q.1.1 / ε.1, q.1.2 / ε.1)| ≤
        ENNReal.ofReal r.toReal := by
          apply ENNReal.ofReal_le_ofReal
          rw [hid, abs_mul, abs_of_pos ε.2, abs_neg]
          have h := mul_le_mul_of_nonneg_left hreal' ε.2.le
          nlinarith [mul_nonneg (show 0 ≤ r.toReal / 3 by positivity) (sub_nonneg.mpr hεn)]
    _ = r := ENNReal.ofReal_toReal hrfinite
    _ ≤ η := min_le_left _ _

/-- The corrector statement `rem:corrector`, assuming
`busemann_eternal_domain_ae` (`SHE`, `KM-PROVE-MAIN-ETERNAL-DOMAIN`) and
`busemann_shape` (`thm:b-shape`, `KM-PROVE-MAIN-SHAPE`). -/
theorem busemann_corrector_provider_of_deps
    (h_eternal : ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (_hW : GreensCDRP.IsWhiteNoise P.1 W)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 W Z B),
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧
        ∀ ω ∈ E, B ω ∈ busemannEternalDomain (Z ω))
    (h_shape : ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (_hW : GreensCDRP.IsWhiteNoise P.1 W)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ),
      ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        ∃ heq : lam ∈ equalSignDomain (B ω), ∀ C : ℝ, 0 < C →
          Tendsto (cocycleExpandingBoxError
            (unsignedBusemann (B ω) ⟨lam, heq⟩) lam C) atTop (𝓝 0))
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (p : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∃ heq : -p ∈ equalSignDomain (B ω),
        is_hopf_cole_corrector (Z ω) p (busemannCorrector (B ω) p heq) ∧
        ∀ K : Set (ℝ × ℝ), IsCompact K →
          Tendsto (correctorCompactError (busemannCorrector (B ω) p heq) K)
            (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) := by
  -- Intersect the eternal-domain event with the fixed-slope shape event.
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨E, hEm, hE, hdomain⟩ := h_eternal ι P W hW hrecall Z hZ B hB
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E := by
    rw [ae_iff]
    change HermiteSobolev.completedMeasure P.1 Eᶜ = 0
    rw [measure_compl hEm (measure_ne_top _ _), hE, measure_univ, tsub_self]
  filter_upwards [hEae, h_shape ι P W hW hrecall Z hZ B hB (-p)] with ω hω hs
  obtain ⟨heq, hshape⟩ := hs
  -- Use the same equal-sign witness in recovery and compact rescaling.
  exact ⟨heq, busemann_corrector_recovery_of_eternal_domain _ _ _ heq (hdomain ω hω),
    fun K hK => corrector_compact_limit _ _ heq hshape K hK⟩

/-- The Busemann corrector has the recovery and compact rescaling properties
of `rem:corrector`, using `SHE` and `thm:b-shape`. -/
theorem busemann_corrector_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (p : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∃ heq : -p ∈ equalSignDomain (B ω),
        is_hopf_cole_corrector (Z ω) p (busemannCorrector (B ω) p heq) ∧
        ∀ K : Set (ℝ × ℝ), IsCompact K →
          Tendsto (correctorCompactError (busemannCorrector (B ω) p heq) K)
            (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) := by
  exact busemann_corrector_provider_of_deps
    busemann_eternal_domain_ae_provider busemann_shape_provider
    ι P W hW hrecall Z hZ B hB p

end KPZErgodicity

end
