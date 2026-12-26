module

public import GreensCDRP.Noise.SpaceTimeNoise
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
import GaussianAnalysis.Isonormal.JointRepresentative
import GaussianAnalysis.Law.Orthonormal
import GreensCDRP.Walsh.GaussianCombination
import HermiteSobolev.Gaussian.CanonicalLaw

/-! # The Borel canonical projection for space-time white noise -/

@[expose] public section

noncomputable section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal

private theorem map_white_noise {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W) (f : L2) :
    μ.map (W f) = gaussianReal 0 (‖f‖₊ ^ 2) := by
  simpa only [Fin.sum_univ_one, one_mul, one_smul] using
    GreensCDRP.map_sum_mul_eq_gaussianReal μ W hW 1 (fun _ => 1) (fun _ => f)

private theorem hermite_coordinates_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (b : HilbertBasis (ℕ × ℕ) ℝ L2) :
    MeasurePreserving (fun ω i => W (b i) ω) μ
      (Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1)) := by
  let X : Ω → (ℕ × ℕ) → ℝ := fun ω i => W (b i) ω
  have hX : Measurable X := measurable_pi_iff.2 fun i => hW.1 (b i)
  refine ⟨hX, (Measure.isProjectiveLimit_infinitePi _).unique ?_ |>.symm⟩
  intro s
  -- A finite restriction is a standard Gaussian vector in the orthonormal coordinates.
  let n := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  have horth : Orthonormal ℝ (fun i => b (e i)) :=
    b.orthonormal.comp _ (Subtype.val_injective.comp e.injective)
  have hW' : GaussianAnalysis.IsIsonormalProcess μ W := hW
  have hfinite := GaussianAnalysis.isIsonormalProcess_hasLaw_orthonormal μ W hW' n _ horth
  -- Forget the Euclidean norm and restore the original indices to get the finite product law.
  let u := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hu : MeasurePreserving u (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := ⟨u.measurable, map_pi_eq_stdGaussian⟩
  have hreindex := measurePreserving_piCongrLeft (fun _ : s => gaussianReal 0 1) e
  have hlaw := (hreindex.comp (MeasurePreserving.symm u hu)).hasLaw.comp hfinite
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) e ∘ u.symm) ∘
      (fun ω => WithLp.toLp 2 (fun i => W (b (e i)) ω)) = s.restrict ∘ X := by
    funext ω i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply, u,
      MeasurableEquiv.toLp_symm_apply, Finset.restrict_def, X]
  rw [Measure.map_map s.measurable_restrict hX]
  change μ.map (s.restrict ∘ X) = _
  rw [← heq]
  exact hlaw.map_eq

private theorem evaluation_ae_eq_white_noise {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (ι : Inclusion) (π : Ω → HDual) (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (hπ : ∀ᵐ ω ∂μ, ∀ i, π ω (sobolevBasis i) = (hermiteWeight i)⁻¹ * W (b i) ω)
    (f : H) : evaluation f ∘ π =ᵐ[μ] W (ι.1 f) := by
  classical
  have hW' : GaussianAnalysis.IsIsonormalProcess μ W := hW
  obtain ⟨T, hT, _⟩ := hW'.exists_linearIsometry_provider μ W
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset (ℕ × ℕ)))
  let fₙ (n : ℕ) : H := ∑ i ∈ s n, sobolevBasis.repr f i • sobolevBasis i
  -- Match the two evaluations on the finite Sobolev basis sums.
  have hfinite (n : ℕ) : evaluation (fₙ n) ∘ π =ᵐ[μ] W (ι.1 (fₙ n)) := by
    have hsum := hW'.sum_ae (s n) (fun i => sobolevBasis.repr f i * (hermiteWeight i)⁻¹) b
    have hιsum : ι.1 (fₙ n) =
        ∑ i ∈ s n, (sobolevBasis.repr f i * (hermiteWeight i)⁻¹) • b i := by
      simp only [fₙ, map_sum, map_smul, inclusion_sobolev_basis_eq_smul ι b hb, smul_smul]
    filter_upwards [hπ, hsum] with ω hω hlin
    change π ω (fₙ n) = W (ι.1 (fₙ n)) ω
    rw [hιsum, hlin]
    simp only [fₙ, map_sum, map_smul, hω, smul_eq_mul, mul_assoc]
  -- The ambient side converges in L² by the white-noise isometry.
  have hf : Tendsto fₙ atTop (𝓝 f) := (sobolevBasis.hasSum_repr f).comp hs
  have hL2 : Tendsto (fun n => T (ι.1 (fₙ n))) atTop (𝓝 (T (ι.1 f))) :=
    (T.continuous.comp ι.1.continuous).continuousAt.tendsto.comp hf
  have hmeasure : TendstoInMeasure μ (fun n => W (ι.1 (fₙ n))) atTop (W (ι.1 f)) :=
    (tendstoInMeasure_of_tendsto_Lp hL2).congr (fun n => hT _) (hT _)
  -- Continuity of each dual evaluation identifies the pointwise limit of the same sums.
  have hpoint : ∀ᵐ ω ∂μ,
      Tendsto (fun n => W (ι.1 (fₙ n)) ω) atTop (𝓝 (evaluation f (π ω))) := by
    filter_upwards [ae_all_iff.2 hfinite] with ω hω
    have heq : (fun n => W (ι.1 (fₙ n)) ω) = fun n => π ω (fₙ n) :=
      funext fun n => (hω n).symm
    rw [heq]
    exact (π ω).continuous.continuousAt.tendsto.comp hf
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae
      (fun n => (hW.1 (ι.1 (fₙ n))).aestronglyMeasurable) hpoint) hmeasure

/-- The characteristic-functional step uses the approved correction KPZ-WN-01
to `sec:WNsetting`, which gives the factor `exp (−‖ι f‖₂² / 2)`. -/
private theorem map_isCanonicalLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (ι : Inclusion) (π : Ω → HDual) (hm : Measurable π)
    (hπ : ∀ f, evaluation f ∘ π =ᵐ[μ] W (ι.1 f)) :
    IsCanonicalLaw ι (μ.map π) := by
  have : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨inferInstance, fun f => ?_⟩
  -- Each integrand has modulus one. Its integral is the ambient Gaussian characteristic function.
  have he : Measurable (fun φ : HDual => Complex.exp (Complex.I * (evaluation f φ : ℂ))) :=
    Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_evaluation f)))
  refine ⟨Integrable.of_bound he.aestronglyMeasurable 1
    (ae_of_all _ fun φ => (Complex.norm_exp_I_mul_ofReal (evaluation f φ)).le), ?_⟩
  rw [integral_map hm.aemeasurable he.aestronglyMeasurable]
  calc
    _ = ∫ ω, Complex.exp (1 * (W (ι.1 f) ω : ℂ) * Complex.I) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hπ f] with ω hω
      change evaluation f (π ω) = W (ι.1 f) ω at hω
      rw [hω, one_mul, mul_comm Complex.I]
    _ = charFun (μ.map (W (ι.1 f))) 1 := by
      rw [charFun_apply_real, integral_map (hW.1 (ι.1 f)).aemeasurable (by fun_prop)]
      simp only [Complex.ofReal_one]
    _ = _ := by
      rw [map_white_noise μ W hW, charFun_gaussianReal]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, one_pow,
        mul_one, zero_sub, NNReal.coe_pow, coe_nnnorm, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat, neg_div]

/-- `sec:WNsetting` supplies the normalized Hermite basis and the reciprocal-weight
summability used in this construction. The Lean transfer builds a Borel projection
from the ambient white-noise coordinates, identifies its law, and proves agreement
of each fixed test by comparing the L² classes on the dense inclusion range.
The characteristic-functional calculation uses the approved correction KPZ-WN-01. -/
theorem raw_noise_factor {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
    (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω) :
    ∃ π : Ω → HDual, MeasurePreserving π μ P.1 ∧
      (∀ f, W f =ᵐ[μ] W₀ f ∘ π) := by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  let X : Ω → (ℕ × ℕ) → ℝ := fun ω i => W (b i) ω
  have hX := hermite_coordinates_law μ W hW b
  -- Synthesize one measurable dual from this standard Gaussian sequence.
  have hw : Summable (fun i : ℕ × ℕ => (hermiteWeight i)⁻¹ ^ 2) := by
    simpa only [inv_pow, hermiteWeight_sq] using summable_reciprocal_hermite_weights
  obtain ⟨Φ, hΦ, hΦcoord⟩ :=
    exists_measurable_dual_gaussian_series sobolevBasis (fun i => (hermiteWeight i)⁻¹) hw
  let π : Ω → HDual := Φ ∘ X
  have hm : Measurable π := hΦ.comp hX.measurable
  have hcoord : ∀ᵐ ω ∂μ, ∀ i,
      π ω (sobolevBasis i) = (hermiteWeight i)⁻¹ * W (b i) ω :=
    hX.quasiMeasurePreserving.ae hΦcoord
  have heval (f : H) : evaluation f ∘ π =ᵐ[μ] W (ι.1 f) :=
    evaluation_ae_eq_white_noise μ W hW ι π b hb hcoord f
  -- The characteristic functional identifies the pushforward with the supplied canonical law.
  have hmp : MeasurePreserving π μ P.1 :=
    ⟨hm, (CanonicalMeasure.exists_unique ι).unique
      (map_isCanonicalLaw μ W hW ι π hm heval) P.property⟩
  refine ⟨π, hmp, ?_⟩
  -- Compare the L² classes on the dense inclusion range using the supplied evaluation recall.
  have hW' : GaussianAnalysis.IsIsonormalProcess μ W := hW
  have hW₀' : GaussianAnalysis.IsIsonormalProcess P.1 W₀ := hW₀
  obtain ⟨T, hT, _⟩ := hW'.exists_linearIsometry_provider μ W
  obtain ⟨T₀, hT₀, _⟩ := hW₀'.exists_linearIsometry_provider P.1 W₀
  let S := (Lp.compMeasurePreservingₗᵢ ℝ π hmp).comp T₀
  have hS (f : L2) : (S f : Ω → ℝ) =ᵐ[μ] W₀ f ∘ π :=
    (Lp.coeFn_compMeasurePreserving (T₀ f) hmp).trans
      (hmp.quasiMeasurePreserving.ae (hT₀ f))
  have hTS : (T : L2 → Lp ℝ 2 μ) = S := by
    apply Continuous.ext_on (Inclusion.continuous_injective_denseRange ι).2.2
      T.continuous S.continuous
    rintro _ ⟨f, rfl⟩
    apply Lp.ext
    have hrecallπ : evaluation f ∘ π =ᵐ[μ] W₀ (ι.1 f) ∘ π :=
      ae_of_all μ fun ω => (hrecall f (π ω)).symm
    exact (hT _).trans ((heval f).symm.trans (hrecallπ.trans (hS _).symm))
  intro f
  have hf := hT f
  change (T f : Ω → ℝ) =ᵐ[μ] W f at hf
  rw [congrFun hTS f] at hf
  exact hf.symm.trans (hS f)

end KPZErgodicity.RealizationTransfer.Proofs

end
