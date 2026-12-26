module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerMeshDensity
public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofsAux
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import GreensCDRP.InitialConditions.Provider.ChapmanKolmogorov
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import GreensCDRP.GaussianAdapters.PlaneSeparability
public import GreensCDRP.GaussianAdapters.Predicates
public import GaussianAnalysis.Isonormal.Existence
public import GaussianAnalysis.Isonormal.LinearIsometry
public import Mathlib.Probability.Kernel.CondDistrib
import GreensCDRP.Polymer.GridDeletionAux
import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZErgodicity

open GreensCDRP AppendixCExtension

/-- The finite ICM–Dirac window laws used in `sem-pol.a`, with their terminal pin,
endpoint-inclusive marginals and Hölder support. -/
def HasGenericPolymerWindows (z : NormalizedGreenFunction) : Prop :=
  ∀ (r t : ℝ) (hrt : r < t) (f : ↥icm) (y : ℝ),
    ∃ L : PathLaw r t,
      (∀ᵐ X ∂L.toMeasure, X ⟨t, hrt.le, le_rfl⟩ = y) ∧
      (∀ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
        L.toMeasure {X | pathHolderSeminorm η X < ⊤} = 1) ∧
      ∀ (k : ℕ) (τ : Fin (k + 2) → Set.Icc r t) (hτ : StrictMono τ)
        (hr : (τ 0).1 = r) (ht : (τ (Fin.last (k + 1))).1 = t),
        ∃ hPair hdenPos hdenFinite hpartitionField hstep,
          L.toMeasure.map (fun X i => X (τ i)) =
            m2mFiniteDimLaw z 1 r t hrt f.1 (Measure.dirac y)
              hPair τ hτ hr ht hdenPos hdenFinite hpartitionField hstep

/-- The Green composition identity of `eq:CK` at temperature one, with
integrability on each ordered triple of times. -/
def HasGenericPolymerCK (z : NormalizedGreenFunction) : Prop :=
  ∀ (r x s t y : ℝ) (hrs : r < s) (hst : s < t),
    Integrable (fun w => greenFunction z 1 s w t y hst * greenFunction z 1 r x s w hrs) ∧
    greenFunction z 1 r x t y (hrs.trans hst) =
      ∫ w, greenFunction z 1 s w t y hst * greenFunction z 1 r x s w hrs

private theorem physical_windows_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise μ W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField μ W Z) :
    ∀ᵐ ω ∂μ, HasGenericPolymerWindows (Z ω) ∧ HasGenericPolymerCK (Z ω) := by
  -- Use the same characterized law in all three finite-window providers.
  filter_upwards [existsUnique_icm_dirac_polymer_ae_provider μ W hW Z hZ,
    icm_dirac_polymer_terminal_ae_provider μ W hW Z hZ,
    icm_dirac_polymer_holder_ae_provider μ W hW Z hZ,
    icm_dirac_polymer_finite_dim_law_ae_provider μ W hW Z hZ,
    GreensCDRP.Provider.greenFunction_chapman_kolmogorov Ω μ W hW Z hZ]
    with ω hex hpin hholder hmesh hck
  constructor
  · intro r t hrt f y
    obtain ⟨L, hL⟩ := (hex r t hrt f y).exists
    exact ⟨L, (mem_ae_iff_prob_eq_one
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).mpr
        (hpin r t hrt f y L hL), hholder r t hrt f y L hL, hmesh r t hrt f y L hL⟩
  · intro r x s t y hrs hst
    exact hck r x t y 1 s hrs hst

private noncomputable def futureGreen (S : ℝ) (z : NormalizedGreenFunction) : C(US S, ℝ) where
  toFun q := greenFunction z 1 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2
  continuous_toFun := by
    have hgap (q : US S) : 0 < q.1.2.2.1 - q.1.1 := sub_pos.mpr q.2.2
    have hsqrt (q : US S) :
        Real.sqrt (2 * Real.pi * (q.1.2.2.1 - q.1.1)) ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hgap q))).ne'
    have hden (q : US S) : 2 * (q.1.2.2.1 - q.1.1) ≠ 0 :=
      (mul_pos (by norm_num) (hgap q)).ne'
    have hformula (q : US S) :
        greenFunction z 1 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2 =
        (Real.sqrt (2 * Real.pi * (q.1.2.2.1 - q.1.1)))⁻¹ *
          Real.exp (-((q.1.2.2.2 - q.1.2.1) ^ 2) / (2 * (q.1.2.2.1 - q.1.1))) *
          z (⟨q.1, q.2.2.le⟩, 1) := by
      simp [greenFunction, normalizedGreen, heat,
        show q.1.2.2.1 - q.1.1 ∈ Set.Ioi (0 : ℝ) from hgap q]
    simp_rw [hformula]
    fun_prop

private theorem measurable_futureGreen (S : ℝ) : Measurable (futureGreen S) := by
  let : LocallyCompactSpace (US S) := by
    change LocallyCompactSpace {q : ℝ × ℝ × ℝ × ℝ | S ≤ q.1 ∧ q.1 < q.2.2.1}
    exact ((isClosed_le continuous_const continuous_fst).isLocallyClosed.inter
      (isOpen_lt continuous_fst (by fun_prop)).isLocallyClosed).locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  exact (ContinuousMap.measurable_eval _).const_mul _

-- A conditional distribution keeps the graph of the readout and the Borel
-- source event together. Positive mass of the section gives a matching sample.
private theorem measurable_readout_event
    {A B : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace B] [MeasurableEq B] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : A → B) (hf : Measurable f) (G : Set A) (hG : MeasurableSet G)
    (hfull : ∀ᵐ a ∂μ, a ∈ G) :
    ∃ H : Set B, MeasurableSet H ∧ (∀ᵐ b ∂μ.map f, b ∈ H) ∧ H ⊆ f '' G := by
  let D : Set (B × A) := {p | p.2 ∈ G ∧ f p.2 = p.1}
  have hD : MeasurableSet D :=
    (measurable_snd hG).inter (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)
  let K := condDistrib id f μ
  let H : Set B := {b | K b (Prod.mk b ⁻¹' D) = 1}
  have hH : MeasurableSet H :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hD) measurable_const
  have hgraph : ∀ᵐ p ∂(μ.map f) ⊗ₘ K, p ∈ D := by
    rw [compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable]
    exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable hD).mpr
      (hfull.mono fun _ ha => ⟨ha, rfl⟩)
  refine ⟨H, hH, ?_, ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_compProd hgraph] with b hb
    exact (mem_ae_iff_prob_eq_one (measurable_prodMk_left hD)).mp hb
  · intro b hb
    have hne : (Prod.mk b ⁻¹' D).Nonempty := by
      by_contra h
      have he := Set.not_nonempty_iff_eq_empty.mp h
      change K b (Prod.mk b ⁻¹' D) = 1 at hb
      simp [he] at hb
    obtain ⟨a, ha, he⟩ := hne
    exact ⟨a, ha, he⟩

/-- On one measurable future-Green event under each Appendix C restart
(`431`, `NEBus245`), the Green coordinate agrees with a field admitting all
finite windows of `sem-pol.a` and the composition rule `eq:CK`. The transport
uses `normalizedGreenField_identDistrib_of_whiteNoise`,
`readouts_measurable_provider` and the `IsExtension` restriction law. -/
theorem genericPolymer_restart_windows_ae
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P]
    (ν : Measure Gamma) (hν : IsExtension M P ν) (S : ℝ) :
    ∀ᵐ γ ∂ν, ∃ z : NormalizedGreenFunction, HasGenericPolymerWindows z ∧
      HasGenericPolymerCK z ∧
      ∀ (r x t y : ℝ), S ≤ r → ∀ hrt : r < t,
        greenFunction z 1 r x t y hrt = γ.1 ⟨(r, x, t, y), hrt⟩ := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : IsProbabilityMeasure (sampleProbability M) := (sample_probability_provider M).2.1
  let : TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :=
    GreensCDRP.GaussianAdapters.separableSpace_plane_L2
  -- Use a Borel white-noise realization so its conditional distribution exists.
  let μ := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨Φ, hΦmean, hΦGaussian⟩ := GaussianAnalysis.exists_productGaussian_isometry
    (H := Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
  let W : SpaceTimeNoise (ℕ → ℝ) := fun f => (Φ f : (ℕ → ℝ) → ℝ)
  have hW : IsWhiteNoise μ W := (GreensCDRP.GaussianAdapters.isWhiteNoise_iff μ W).mpr
    (GaussianAnalysis.isIsonormalProcess_of_linearIsometry μ Φ hΦmean hΦGaussian)
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ μ W hW
  obtain ⟨N, hNsub, hNm, hNzero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (physical_windows_ae μ W hW Z hZ))
  have hG : ∀ᵐ a ∂μ, a ∈ Nᶜ := by
    rw [ae_iff]
    simpa using hNzero
  let f := futureGreen S ∘ Z
  have hf : Measurable f := (measurable_futureGreen S).comp hZ.1
  obtain ⟨H, hHm, hfull, hH⟩ := measurable_readout_event μ f hf Nᶜ hNm.compl hG
  -- The normalized-field law gives the same future readout under the supplied model.
  have hid := (normalizedGreenField_identDistrib_of_whiteNoise μ M.probability W M.noise
    hW M.whiteNoise Z M.green hZ M.rnField).comp (measurable_futureGreen S)
  have hphys : ∀ᵐ a ∂M.probability, coSheS M S a ∈ H := by
    rw [hid.map_eq] at hfull
    exact (ae_map_iff ((measurable_futureGreen S).comp M.rnField.1).aemeasurable
      hHm).mp hfull
  have hsample := (show MeasurePreserving (Subtype.val : Sample M → Ω)
      (sampleProbability M) M.probability from
    ⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩).quasiMeasurePreserving.ae hphys
  -- The same Green coordinate appears in the joint restart and in the restriction.
  have hpair := (measurePreserving_fst (μ := sampleProbability M)
    (ν := P)).quasiMeasurePreserving.ae hsample
  have hjoint := (readouts_measurable_provider M).1 S |>.1
  have hrestart : ∀ᵐ q ∂pS M P S, q.1 ∈ H := by
    rw [pS, ae_map_iff hjoint.aemeasurable (hHm.preimage measurable_fst)]
    exact hpair
  rw [← hν.2 S, ae_map_iff (continuous_restrictS S).measurable.aemeasurable
    (hHm.preimage measurable_fst)] at hrestart
  filter_upwards [hrestart] with γ hγ
  obtain ⟨a, ha, he⟩ := hH hγ
  have hgood : HasGenericPolymerWindows (Z a) ∧ HasGenericPolymerCK (Z a) :=
    not_not.mp (fun hb => ha (hNsub hb))
  refine ⟨Z a, hgood.1, hgood.2, ?_⟩
  intro r x t y hSr hrt
  exact ContinuousMap.congr_fun he ⟨(r, x, t, y), hSr, hrt⟩

/-- The generic backward transition densities compose by `eq:CK` and
`NEBus245`. The same strict-time Green field is used for all three links. -/
theorem genericPolymerDensity_chapmanKolmogorov
    (γ : Gamma) (z : NormalizedGreenFunction) (hck : HasGenericPolymerCK z)
    (hadd : ∀ r x s y t z : ℝ,
      genericCocycle γ r x s y + genericCocycle γ s y t z =
        genericCocycle γ r x t z)
    (r x s t y : ℝ) (hrs : r < s) (hst : s < t)
    (hgreen : ∀ (a v b w : ℝ), r ≤ a → ∀ hab : a < b,
      greenFunction z 1 a v b w hab = genericGreen γ a v b w hab) :
    Integrable (fun w =>
      genericPolymerDensity γ s t hst w y * genericPolymerDensity γ r s hrs x w) ∧
    genericPolymerDensity γ r t (hrs.trans hst) x y =
      ∫ w, genericPolymerDensity γ s t hst w y * genericPolymerDensity γ r s hrs x w := by
  obtain ⟨hi, he⟩ := hck r x s t y hrs hst
  simp_rw [hgreen s _ t y hrs.le hst, hgreen r x s _ le_rfl hrs] at hi he
  rw [hgreen r x t y le_rfl (hrs.trans hst)] at he
  -- Additivity removes the intermediate point from the exponential weight.
  have hfactor (w : ℝ) :
      genericPolymerDensity γ s t hst w y * genericPolymerDensity γ r s hrs x w =
      (genericGreen γ s w t y hst * genericGreen γ r x s w hrs) *
        Real.exp (genericCocycle γ t y r x) := by
    unfold genericPolymerDensity genericRecoveryIntegrand
    rw [← hadd t y s w r x, Real.exp_add]
    ring
  simp_rw [hfactor]
  exact ⟨hi.mul_const _, by rw [integral_mul_const, ← he]; rfl⟩

private theorem measurable_genericDensity (γ : AppendixCExtension.Gamma)
    {A : Type*} [MeasurableSpace A] {z x : A → ℝ} (hz : Measurable z) (hx : Measurable x)
    {r s : ℝ} (hrs : r < s) :
    Measurable (fun u => genericPolymerDensity γ r s hrs (z u) (x u)) := by
  unfold genericPolymerDensity genericRecoveryIntegrand genericGreen genericCocycle
  exact ((γ.1.continuous.measurable).comp
    ((measurable_const.prodMk (hz.prodMk (measurable_const.prodMk hx))).subtype_mk)).mul
    ((γ.2.continuous.measurable.comp
      (measurable_const.prodMk (hx.prodMk (measurable_const.prodMk hz)))).exp)

/-- The product of generic transition densities in `NEBus245` and `sem-pol.a`
is measurable on the coordinates before the terminal pin. -/
theorem measurable_genericMeshDensity (γ : AppendixCExtension.Gamma)
    (t y : ℝ) (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Measurable (genericPolymerMeshDensity γ t y n τ hτ) := by
  have hsnoc : Measurable (fun u : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) u y) :=
    (Continuous.finSnoc (A := fun _ => ℝ) continuous_id continuous_const).measurable
  exact Finset.measurable_prod _ fun i _ =>
    measurable_genericDensity γ ((measurable_pi_apply _).comp hsnoc)
      ((measurable_pi_apply _).comp hsnoc) (hτ Fin.castSucc_lt_succ)

private noncomputable abbrev meshLaw (γ : Gamma) {t : ℝ} (y : ℝ)
    {n : ℕ} (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Measure (Fin n → ℝ) :=
  volume.withDensity (fun u => ENNReal.ofReal (genericPolymerMeshDensity γ t y n τ hτ u))

private theorem genericDensity_nonneg (γ : Gamma)
    (hpos : ∀ (a b : ℝ) (hab : a < b) (x v : ℝ), 0 < genericGreen γ a x b v hab)
    {a b : ℝ} (hab : a < b) (x v : ℝ) :
    0 ≤ genericPolymerDensity γ a b hab x v :=
  mul_nonneg (hpos a b hab x v).le (Real.exp_pos _).le

private theorem mesh_density_ofReal (γ : Gamma)
    (hpos : ∀ (a b : ℝ) (hab : a < b) (x v : ℝ), 0 < genericGreen γ a x b v hab)
    {t y : ℝ} {n : ℕ} (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ)
    (u : Fin n → ℝ) :
    ENNReal.ofReal (genericPolymerMeshDensity γ t y n τ hτ u) =
      ∏ i : Fin n, ENNReal.ofReal (genericPolymerDensity γ
        (τ i.castSucc).1 (τ i.succ).1 (hτ Fin.castSucc_lt_succ)
        (Fin.snoc (α := fun _ => ℝ) u y i.castSucc) (Fin.snoc (α := fun _ => ℝ) u y i.succ)) := by
  unfold genericPolymerMeshDensity
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => genericDensity_nonneg γ hpos _ _ _)

private theorem genericDensity_congr (γ : Gamma) {r s r' s' x y : ℝ}
    (hr : r = r') (hs : s = s') (h : r < s) (h' : r' < s') :
    genericPolymerDensity γ r s h x y = genericPolymerDensity γ r' s' h' x y := by
  subst r' s'
  rfl

-- At the first time there is one factor to integrate, whose mass is one.
private theorem mesh_map_remove_first (γ : Gamma)
    (hnorm : ∀ (a b : ℝ) (hab : a < b) (v : ℝ),
      Integrable (fun x => genericPolymerDensity γ a b hab x v) ∧
      (∫ x, genericPolymerDensity γ a b hab x v) = 1)
    (hpos : ∀ (a b : ℝ) (hab : a < b) (x v : ℝ), 0 < genericGreen γ a x b v hab)
    {t : ℝ} (y : ℝ) {n : ℕ} (τ : Fin (n + 2) → Set.Iic t) (hτ : StrictMono τ) :
    let σ := τ ∘ Fin.succ
    let hσ := hτ.comp Fin.strictMono_succ
    (meshLaw γ y τ hτ).map (Fin.removeNth (0 : Fin (n + 1))) = meshLaw γ y σ hσ := by
  intro σ hσ
  apply grid_map_withDensity_removeNth _ _ _
    (measurable_genericMeshDensity γ t y _ τ hτ).ennreal_ofReal
  intro u
  let v := Fin.snoc (α := fun _ => ℝ) u y 0
  let f (x : ℝ) := genericPolymerDensity γ (τ 0).1 (τ (0 : Fin _).succ).1
    (hτ (Fin.succ_pos 0)) x v
  let c := ENNReal.ofReal (genericPolymerMeshDensity γ t y n σ hσ u)
  have hsplit (x : ℝ) :
      ENNReal.ofReal (genericPolymerMeshDensity γ t y (n + 1) τ hτ
        ((0 : Fin _).insertNth x u)) = ENNReal.ofReal (f x) * c := by
    rw [Fin.insertNth_zero']
    unfold c genericPolymerMeshDensity
    rw [Fin.prod_univ_succ, ENNReal.ofReal_mul]
    · simp only [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
        Fin.castSucc_succ, f, v, σ, Function.comp_apply]
    · exact genericDensity_nonneg γ hpos _ _ _
  simp_rw [hsplit]
  have hm : Measurable (fun x => ENNReal.ofReal (f x)) :=
    (measurable_genericDensity γ measurable_id measurable_const _).ennreal_ofReal
  have h := hnorm _ _ (hτ (Fin.succ_pos 0)) v
  rw [lintegral_mul_const _ hm, ← ofReal_integral_eq_lintegral_ofReal h.1
    (ae_of_all _ (fun x => genericDensity_nonneg γ hpos _ x v)), h.2,
    ENNReal.ofReal_one, one_mul]

-- At an interior time the two incident factors compose by Chapman–Kolmogorov.
private theorem mesh_map_remove_interior (γ : Gamma)
    (hck : ∀ (r x s t y : ℝ) (hrs : r < s) (hst : s < t),
      Integrable (fun w =>
        genericPolymerDensity γ s t hst w y * genericPolymerDensity γ r s hrs x w) ∧
      genericPolymerDensity γ r t (hrs.trans hst) x y =
        ∫ w, genericPolymerDensity γ s t hst w y * genericPolymerDensity γ r s hrs x w)
    (hpos : ∀ (a b : ℝ) (hab : a < b) (x v : ℝ), 0 < genericGreen γ a x b v hab)
    {t : ℝ} (y : ℝ) {k : ℕ} (τ : Fin (k + 3) → Set.Iic t) (hτ : StrictMono τ)
    (p : Fin (k + 1)) :
    let σ := τ ∘ (p.castSucc.succ).succAbove
    let hσ := hτ.comp (Fin.strictMono_succAbove (p.castSucc.succ))
    (meshLaw γ y τ hτ).map p.succ.removeNth = meshLaw γ y σ hσ := by
  intro σ hσ
  apply grid_map_withDensity_removeNth _ _ _
    (measurable_genericMeshDensity γ t y _ τ hτ).ennreal_ofReal
  intro w
  let j := p.castSucc.succ
  let q : Fin (k + 2) → ℝ := Fin.snoc w y
  let v (a : ℝ) : Fin (k + 3) → ℝ := Fin.snoc (p.succ.insertNth a w) y
  let F (a : ℝ) (i : Fin (k + 2)) := ENNReal.ofReal (genericPolymerDensity γ
    (τ i.castSucc).1 (τ i.succ).1 (hτ Fin.castSucc_lt_succ) (v a i.castSucc) (v a i.succ))
  let H (i : Fin (k + 1)) := ENNReal.ofReal (genericPolymerDensity γ
    (σ i.castSucc).1 (σ i.succ).1 (hσ Fin.castSucc_lt_succ) (q i.castSucc) (q i.succ))
  have hj : p.succ.castSucc = j := Fin.castSucc_succ _
  have hv (a : ℝ) (i : Fin (k + 2)) : v a (j.succAbove i) = q i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [v, q, ← hj, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _), Fin.snoc_last]
    · simp only [v, q, ← hj, Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc,
        Fin.insertNth_apply_succAbove]
  have hva (a : ℝ) : v a j = a := by
    simp only [v, ← hj, Fin.snoc_castSucc, Fin.insertNth_apply_same]
  have hleft : j.succAbove p.castSucc = p.castSucc.castSucc := Fin.succAbove_succ_self _
  have hright : j.succAbove p.succ = p.succ.succ :=
    Fin.succAbove_of_le_castSucc _ _ (le_of_eq hj.symm)
  have hF (a : ℝ) (i : Fin (k + 1)) (hi : i ≠ p) : F a (p.succ.succAbove i) = H i := by
    obtain ⟨hi₀, hi₁⟩ := grid_succAbove_adjacent p i hi
    dsimp only [F, H, σ, Function.comp_apply]
    simp only [← hi₀, ← hi₁]
    rw [show v a (p.castSucc.succ.succAbove i.castSucc) = _ from hv a i.castSucc,
      show v a (p.castSucc.succ.succAbove i.succ) = _ from hv a i.succ]
  have hprod (a : ℝ) : (∏ i, F a i) =
      F a p.castSucc * F a p.succ * ∏ i : Fin k, H (p.succAbove i) :=
    grid_prod_split p (F a) H (hF a)
  have hrs : (τ p.castSucc.castSucc).1 < (τ j).1 := hτ Fin.castSucc_lt_succ
  have hst : (τ j).1 < (τ p.succ.succ).1 := hj ▸ hτ Fin.castSucc_lt_succ
  let g (a : ℝ) := genericPolymerDensity γ (τ j).1 (τ p.succ.succ).1 hst a (q p.succ) *
    genericPolymerDensity γ (τ p.castSucc.castSucc).1 (τ j).1 hrs (q p.castSucc) a
  have hpair (a : ℝ) : F a p.castSucc * F a p.succ = ENNReal.ofReal (g a) := by
    have hvleft : v a p.castSucc.castSucc = q p.castSucc := hleft ▸ hv a p.castSucc
    have hvright : v a p.succ.succ = q p.succ := hright ▸ hv a p.succ
    dsimp only [F, g]
    have hval : v a p.castSucc.succ = a := hva a
    simp only [hj, hvleft, hvright, hva, hval]
    rw [ENNReal.ofReal_mul (genericDensity_nonneg γ hpos _ _ _), mul_comm]
  have hg : Measurable (fun a => ENNReal.ofReal (g a)) :=
    ((measurable_genericDensity γ measurable_id measurable_const hst).mul
      (measurable_genericDensity γ measurable_const measurable_id hrs)).ennreal_ofReal
  -- Integrate just the incident factors; the remaining edges are independent of a.
  have hconv := hck _ (q p.castSucc) _ _ (q p.succ) hrs hst
  have hmerge : (∫⁻ a, ENNReal.ofReal (g a)) = H p := by
    rw [← ofReal_integral_eq_lintegral_ofReal hconv.1
      (ae_of_all _ (fun a => mul_nonneg (genericDensity_nonneg γ hpos _ _ _)
        (genericDensity_nonneg γ hpos _ _ _))), ← hconv.2]
    symm
    apply congrArg ENNReal.ofReal
    exact genericDensity_congr γ (congrArg (fun i => (τ i).1) hleft)
      (congrArg (fun i => (τ i).1) hright) _ _
  simp_rw [mesh_density_ofReal γ hpos]
  change (∫⁻ a, ∏ i, F a i) = ∏ i, H i
  simp_rw [hprod, hpair]
  rw [lintegral_mul_const _ hg, hmerge, Fin.prod_univ_succAbove H p]

/-- A generic mesh law projects to any ordered submesh with the same terminal
point, by normalization in `NEBus-tmp` and composition in `eq:CK` and `NEBus245`
as used in `sem-pol.a`. The projection acts on the coordinates before the pin,
using `GreensCDRP.grid_map_withDensity_removeNth` for each deletion. -/
theorem genericPolymerMesh_map_submesh (γ : Gamma)
    (hnorm : ∀ (a b : ℝ) (hab : a < b) (v : ℝ),
      Integrable (fun x => genericPolymerDensity γ a b hab x v) ∧
      (∫ x, genericPolymerDensity γ a b hab x v) = 1)
    (hck : ∀ (r x s t y : ℝ) (hrs : r < s) (hst : s < t),
      Integrable (fun w =>
        genericPolymerDensity γ s t hst w y * genericPolymerDensity γ r s hrs x w) ∧
      genericPolymerDensity γ r t (hrs.trans hst) x y =
        ∫ w, genericPolymerDensity γ s t hst w y * genericPolymerDensity γ r s hrs x w)
    (hpos : ∀ (a b : ℝ) (hab : a < b) (x v : ℝ), 0 < genericGreen γ a x b v hab)
    {t : ℝ} (y : ℝ) {n m : ℕ}
    (σ : Fin (n + 1) → Set.Iic t) (hσ : StrictMono σ)
    (τ : Fin (m + 1) → Set.Iic t) (hτ : StrictMono τ)
    (ι : Fin m ↪o Fin n) (hι : ∀ i, σ (ι i).castSucc = τ i.castSucc)
    (hend : σ (Fin.last n) = τ (Fin.last m)) :
    (volume.withDensity (fun u => ENNReal.ofReal (genericPolymerMeshDensity γ t y n σ hσ u))).map
      (fun q => q ∘ ι) =
      volume.withDensity (fun u => ENNReal.ofReal (genericPolymerMeshDensity γ t y m τ hτ u)) := by
  change (meshLaw γ y σ hσ).map (fun q => q ∘ ι) = meshLaw γ y τ hτ
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hmn : m ≤ n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ι ι.injective
    rcases hmn.eq_or_lt with heq | hlt
    · subst m
      have hindex (i : Fin n) : ι i = i := ι.strictMono.apply_eq
      have htimes : σ = τ := by
        funext i
        refine Fin.lastCases hend (fun j => ?_) i
        simpa only [hindex] using hι j
      subst τ
      rw [show (fun q : Fin n → ℝ => q ∘ ι) = id by
        funext q i
        exact congrArg q (hindex i), Measure.map_id]
    · -- A proper submesh omits a preterminal index. Factor through its deletion.
      have hns : ¬ Function.Surjective ι := by
        intro hs
        have := Fintype.card_le_of_surjective ι hs
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨p, hp⟩ : ∃ p, ∀ i, ι i ≠ p := by
        simpa only [Function.Surjective, not_forall, not_exists] using hns
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      let δ := p.castSucc.succAbove
      let ρ := σ ∘ δ
      have hρ : StrictMono ρ := hσ.comp (Fin.strictMono_succAbove _)
      have hdeleteAt (a : Fin (k + 1)) :
          (meshLaw γ y σ hσ).map a.removeNth =
            meshLaw γ y (σ ∘ a.castSucc.succAbove)
              (hσ.comp (Fin.strictMono_succAbove _)) := by
        refine Fin.cases ?_ (fun j => ?_) a
        · exact mesh_map_remove_first γ hnorm hpos y σ hσ
        · cases k with
          | zero => exact Fin.elim0 j
          | succ k =>
            simpa only [Fin.castSucc_succ] using mesh_map_remove_interior γ hck hpos y σ hσ j
      have hdelete : (meshLaw γ y σ hσ).map p.removeNth = meshLaw γ y ρ hρ := hdeleteAt p
      let j : Fin m ↪o Fin k :=
        (OrderEmbedding.ofStrictMono (fun i => (⟨ι i, hp i⟩ : {a // a ≠ p}))
          ι.strictMono).trans (finSuccAboveOrderIso p).symm.toOrderEmbedding
      have hj (i : Fin m) : p.succAbove (j i) = ι i :=
        congrArg Subtype.val ((finSuccAboveOrderIso p).apply_symm_apply ⟨ι i, hp i⟩)
      have htimes (i : Fin m) : ρ (j i).castSucc = τ i.castSucc := by
        simpa only [ρ, δ, Function.comp_apply, Fin.castSucc_succAbove_castSucc, hj] using hι i
      have hlast : ρ (Fin.last k) = τ (Fin.last m) := by
        simpa only [ρ, δ, Function.comp_apply,
          Fin.succAbove_ne_last_last (Fin.castSucc_ne_last p)] using hend
      have hmap : Measurable (fun q : Fin k → ℝ => q ∘ j) :=
        Measurable.of_eval fun i => measurable_pi_apply (j i)
      have hremove : Measurable (p.removeNth : (Fin (k + 1) → ℝ) → Fin k → ℝ) :=
        Measurable.of_eval fun i => measurable_pi_apply (p.succAbove i)
      have hcomp : (fun q : Fin k → ℝ => q ∘ j) ∘ p.removeNth = (fun q => q ∘ ι) := by
        funext q i
        exact congrArg q (hj i)
      rw [← hcomp, ← Measure.map_map hmap hremove, hdelete]
      exact ih k (Nat.lt_succ_self k) ρ hρ j htimes hlast

end KPZErgodicity

end
