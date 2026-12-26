module

public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioMartingale
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPolymerPast
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.Data.Finset.Sort
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioTimeFilter
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericProfile
import KPZErgodicity.Main.Provider.StationaryExtension.StationaryExtensionProperties
import KPZErgodicity.Main.PolymerSpeed.ReverseRatioConvergence

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

universe u

private theorem continuous_genericGreen {A : Type*} [TopologicalSpace A]
    (γ : AppendixCExtension.Gamma) {f : A → ℝ × ℝ × ℝ × ℝ} (hf : Continuous f)
    (h : ∀ a, (f a).1 < (f a).2.2.1) :
    Continuous (fun a => genericGreen γ (f a).1 (f a).2.1 (f a).2.2.1 (f a).2.2.2 (h a)) :=
  γ.1.continuous.comp (hf.subtype_mk h)

private theorem continuous_genericPointRatio (γ : AppendixCExtension.Gamma)
    (s x t y : ℝ) :
    Continuous (fun p : GenericRatioTime γ s t y × ℝ => genericPointRatio γ s x t y p.1 p.2) := by
  apply Continuous.div
  · exact continuous_genericGreen γ (f := fun p : GenericRatioTime γ s t y × ℝ => (p.1.1, p.2, s, x)) (by fun_prop)
      (fun p => p.1.2.1)
  · exact continuous_genericGreen γ (f := fun p : GenericRatioTime γ s t y × ℝ => (p.1.1, p.2, t, y)) (by fun_prop)
      (fun p => p.1.2.2.1)
  · exact fun p => (p.1.2.2.2 _ p.2).ne'

/-- Path continuity and strict Green continuity give the earlier-time version in
`eq:polyMG`. -/
private theorem continuous_genericRatioMartingale (γ : AppendixCExtension.Gamma)
    (s x t y : ℝ) (X : BackwardPolymerPath t) :
    Continuous (fun r : GenericRatioTime γ s t y => genericRatioMartingale γ s x t y r X) :=
  (continuous_genericPointRatio γ s x t y).comp
    (continuous_id.prodMk (X.continuous.comp (continuous_subtype_val.subtype_mk
      (fun r => r.2.2.1.le))))

private theorem measurable_genericPolymerDensity (γ : AppendixCExtension.Gamma)
    (a b : ℝ) (hab : a < b) :
    Measurable (fun zw : ℝ × ℝ => genericPolymerDensity γ a b hab zw.1 zw.2) :=
by
  unfold genericPolymerDensity genericRecoveryIntegrand genericCocycle
  exact ((continuous_genericGreen γ (f := fun zw : ℝ × ℝ => (a, zw.1, b, zw.2)) (by fun_prop)
      (fun _ => hab)).mul
    (γ.2.continuous.comp (show Continuous (fun zw : ℝ × ℝ => (b, zw.2, a, zw.1)) from
      by fun_prop)).rexp).measurable

private theorem measurable_genericPolymerMeshDensity (γ : AppendixCExtension.Gamma)
    (t y : ℝ) (n : ℕ) (τ : Fin (n + 1) → Set.Iic t) (hτ : StrictMono τ) :
    Measurable (genericPolymerMeshDensity γ t y n τ hτ) := by
  unfold genericPolymerMeshDensity
  refine Finset.measurable_prod _ fun i _ => ?_
  have heval : ∀ j : Fin (n + 1), Measurable (fun u : Fin n → ℝ => Fin.snoc (α := fun _ => ℝ) u y j) := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (show Measurable (fun _ : Fin n → ℝ => y) from measurable_const)
    | cast i => simpa only [Fin.snoc_castSucc] using (measurable_pi_apply i)
  exact (measurable_genericPolymerDensity γ _ _ _).comp ((heval _).prodMk (heval _))

private theorem strictMono_snoc_terminal {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : StrictMono a) {t : ℝ} (hat : ∀ i, a i < t) :
    StrictMono (Fin.snoc (fun i => (⟨a i, (hat i).le⟩ : Set.Iic t)) ⟨t, le_rfl⟩) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  induction i using Fin.lastCases with
  | last =>
      simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hat (Fin.last n)
  | cast i =>
      simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
      exact ha (Fin.castSucc_lt_succ (i := i))

private theorem meshDensity_snoc_terminal (γ : AppendixCExtension.Gamma) {n : ℕ}
    (a : Fin (n + 1) → ℝ) (ha : StrictMono a) (t y : ℝ) (hat : ∀ i, a i < t)
    (u : Fin (n + 1) → ℝ) :
    genericPolymerMeshDensity γ t y (n + 1)
      (Fin.snoc (fun i => (⟨a i, (hat i).le⟩ : Set.Iic t)) ⟨t, le_rfl⟩)
      (strictMono_snoc_terminal ha hat) u =
      (∏ i : Fin n, genericPolymerDensity γ (a i.castSucc) (a i.succ)
        (ha (Fin.castSucc_lt_succ (i := i))) (u i.castSucc) (u i.succ)) *
      genericPolymerDensity γ (a (Fin.last n)) t (hat _) (u (Fin.last n)) y := by
  unfold genericPolymerMeshDensity
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

private theorem ratio_mul_density (γ : AppendixCExtension.Gamma)
    (hcoc : ∀ r x s y t z : ℝ, genericCocycle γ r x s y + genericCocycle γ s y t z =
      genericCocycle γ r x t z)
    (s x t y : ℝ) (r : GenericRatioTime γ s t y) (z : ℝ) :
    genericPointRatio γ s x t y r z * genericPolymerDensity γ r.1 t r.2.2.1 z y =
      Real.exp (genericCocycle γ t y s x) * genericPolymerDensity γ r.1 s r.2.1 z x := by
  unfold genericPointRatio genericPolymerDensity genericRecoveryIntegrand
  rw [← hcoc t y s x r.1 z, Real.exp_add]
  field_simp [(r.2.2.2 _ z).ne']

private theorem map_withDensity_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} (hf : Measurable f) {g : B → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext S hS
  rw [Measure.map_apply hf hS, withDensity_apply _ (hf hS), withDensity_apply _ hS,
    Measure.restrict_map hf hS, lintegral_map hg hf]
  rfl

private theorem weighted_mesh_map (γ : AppendixCExtension.Gamma)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (hcoc : ∀ r x s y t z : ℝ, genericCocycle γ r x s y + genericCocycle γ s y t z =
      genericCocycle γ r x t z)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (s x t y : ℝ) (r : GenericRatioTime γ s t y) {n : ℕ}
    (a : Fin (n + 1) → ℝ) (ha : StrictMono a) (hlast : a (Fin.last n) = r.1) :
    (((Q t y).toMeasure).withDensity (fun X => ENNReal.ofReal (genericRatioMartingale γ s x t y r X))).map
      (fun X (i : Fin (n + 1)) => X ⟨a i, (ha.monotone (Fin.le_last i)).trans
        (hlast.le.trans r.2.2.1.le)⟩) =
    ENNReal.ofReal (Real.exp (genericCocycle γ t y s x)) • (Q s x).toMeasure.map
      (fun X (i : Fin (n + 1)) => X ⟨a i, (ha.monotone (Fin.le_last i)).trans
        (hlast.le.trans r.2.1.le)⟩) := by
  have hlt : ∀ i, a i < t := fun i =>
    ((ha.monotone (Fin.le_last i)).trans hlast.le).trans_lt r.2.2.1
  have hls : ∀ i, a i < s := fun i =>
    ((ha.monotone (Fin.le_last i)).trans hlast.le).trans_lt r.2.1
  let R := fun u : Fin (n + 1) → ℝ => genericPointRatio γ s x t y r (u (Fin.last n))
  have hR : Measurable R :=
    ((continuous_genericPointRatio γ s x t y).measurable.comp
      (measurable_const.prodMk (measurable_pi_apply (Fin.last n))))
  let τt : Fin (n + 2) → Set.Iic t := Fin.snoc (fun i => ⟨a i, (hlt i).le⟩) ⟨t, le_rfl⟩
  let τs : Fin (n + 2) → Set.Iic s := Fin.snoc (fun i => ⟨a i, (hls i).le⟩) ⟨s, le_rfl⟩
  have hτt : StrictMono τt := strictMono_snoc_terminal ha hlt
  have hτs : StrictMono τs := strictMono_snoc_terminal ha hls
  let et := fun (X : BackwardPolymerPath t) (i : Fin (n + 1)) => X (τt i.castSucc)
  let es := fun (X : BackwardPolymerPath s) (i : Fin (n + 1)) => X (τs i.castSucc)
  have het : Measurable et := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have ht := (hQ t y).2 (n + 1) τt hτt (by simp [τt])
  have hs := (hQ s x).2 (n + 1) τs hτs (by simp [τs])
  have het_eq : et = (fun X i => X ⟨a i, (hlt i).le⟩) := by simp [et, τt]
  have hes_eq : es = (fun X i => X ⟨a i, (hls i).le⟩) := by simp [es, τs]
  rw [← het_eq, ← hes_eq]
  have hr : (fun X => ENNReal.ofReal (genericRatioMartingale γ s x t y r X)) =
      (ENNReal.ofReal ∘ R) ∘ et := by
    funext X
    simp [R, et, τt, genericRatioMartingale, hlast]
  -- Cancel the denominator Green factor in the last transition of the mesh.
  change (Q t y).toMeasure.map et = _ at ht
  change (Q s x).toMeasure.map es = _ at hs
  rw [hr, map_withDensity_comp _ het (g := ENNReal.ofReal ∘ R) hR.ennreal_ofReal, ht, hs,
    ← withDensity_mul volume (g := ENNReal.ofReal ∘ R)
      (measurable_genericPolymerMeshDensity γ t y _ τt hτt).ennreal_ofReal hR.ennreal_ofReal,
    ← withDensity_smul _ (measurable_genericPolymerMeshDensity γ s x _ τs hτs).ennreal_ofReal]
  congr 1
  funext u
  have hlastDensity := ratio_mul_density γ hcoc s x t y r (u (Fin.last n))
  have hnonneg : ∀ (b c : ℝ) (hbc : b < c) (z w : ℝ),
      0 ≤ genericPolymerDensity γ b c hbc z w :=
    fun b c hbc z w => (mul_pos (hpos b c hbc z w) (Real.exp_pos _)).le
  have hmesh : 0 ≤ genericPolymerMeshDensity γ t y (n + 1) τt hτt u := by
    unfold genericPolymerMeshDensity
    exact Finset.prod_nonneg fun _ _ => hnonneg _ _ _ _ _
  change ENNReal.ofReal (genericPolymerMeshDensity γ t y _ τt hτt u) * ENNReal.ofReal (R u) =
    ENNReal.ofReal (Real.exp (genericCocycle γ t y s x)) *
      ENNReal.ofReal (genericPolymerMeshDensity γ s x _ τs hτs u)
  rw [← ENNReal.ofReal_mul hmesh, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply congrArg ENNReal.ofReal
  rw [meshDensity_snoc_terminal γ a ha t y hlt, meshDensity_snoc_terminal γ a ha s x hls]
  simp only [R, hlast]
  rw [mul_assoc, mul_comm (genericPolymerDensity γ r.1 t _ _ y), hlastDensity]
  ring

private theorem pointRatio_nonneg (γ : AppendixCExtension.Gamma)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (s x t y : ℝ) (r : GenericRatioTime γ s t y) (z : ℝ) :
    0 ≤ genericPointRatio γ s x t y r z :=
  div_nonneg (hpos _ _ r.2.1 _ _).le (r.2.2.2 _ z).le

/-- The one-time marginal and recovery give integrability for the ratio in
`eq:polyMG`, using the cancellation in `Q132`. -/
private theorem integrable_genericRatioMartingale (γ : AppendixCExtension.Gamma)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (hrec : ∀ (s x r t y : ℝ) (hrt : r < t),
      Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (s x t y : ℝ) (r : GenericRatioTime γ s t y) :
    Integrable (genericRatioMartingale γ s x t y r) (Q t y).toMeasure := by
  let a : Fin 1 → ℝ := fun _ => r.1
  have hat : ∀ i, a i < t := fun _ => r.2.2.1
  let τ : Fin 2 → Set.Iic t := Fin.snoc (fun i => ⟨a i, (hat i).le⟩) ⟨t, le_rfl⟩
  have hτ : StrictMono τ := strictMono_snoc_terminal (Subsingleton.strictMono a) hat
  let e := fun (X : BackwardPolymerPath t) (i : Fin 1) => X (τ i.castSucc)
  let R := fun u : Fin 1 → ℝ => genericPointRatio γ s x t y r (u default)
  have he : Measurable e := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hR : Measurable R := (continuous_genericPointRatio γ s x t y).measurable.comp
    (measurable_const.prodMk (measurable_pi_apply default))
  have heq : genericRatioMartingale γ s x t y r = R ∘ e := by
    funext X
    simp [genericRatioMartingale, R, e, τ, a]
  -- Use the one-time density at the denominator root.
  rw [heq, ← integrable_map_measure hR.aestronglyMeasurable he.aemeasurable,
    (hQ t y).2 1 τ hτ (by simp only [τ, Fin.snoc_last])]
  rw [← lintegral_ofReal_ne_top_iff_integrable hR.aestronglyMeasurable
      (ae_of_all _ fun u => pointRatio_nonneg γ hpos s x t y r (u default)),
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_genericPolymerMeshDensity γ t y 1 τ hτ).ennreal_ofReal hR.ennreal_ofReal]
  -- After cancellation the remaining integrand is exactly the recovery integrand.
  have hcancel : ∀ z, genericPolymerDensity γ r.1 t r.2.2.1 z y *
      genericPointRatio γ s x t y r z = genericRecoveryIntegrand γ t y r.1 s x r.2.1 z := by
    intro z
    unfold genericPolymerDensity genericPointRatio genericRecoveryIntegrand
    field_simp [(r.2.2.2 _ z).ne']
  have hdensity (u : Fin 1 → ℝ) : genericPolymerMeshDensity γ t y 1 τ hτ u =
      genericPolymerDensity γ r.1 t r.2.2.1 (u default) y := by
    rw [meshDensity_snoc_terminal γ a (Subsingleton.strictMono a) t y hat]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rfl
  have hweighted (u : Fin 1 → ℝ) :
      ENNReal.ofReal (genericPolymerMeshDensity γ t y 1 τ hτ u) * ENNReal.ofReal (R u) =
      ENNReal.ofReal (genericRecoveryIntegrand γ t y r.1 s x r.2.1 (u default)) := by
    have hd : 0 ≤ genericPolymerDensity γ r.1 t r.2.2.1 (u default) y :=
      mul_nonneg (hpos _ _ _ _ _).le (Real.exp_pos _).le
    rw [hdensity, ← ENNReal.ofReal_mul hd]
    exact congrArg ENNReal.ofReal (hcancel (u default))
  simp_rw [Pi.mul_apply, hweighted]
  have hm := volume_preserving_funUnique (Fin 1) ℝ
  have hi := hrec t y r.1 s x r.2.1
  -- The singleton index carries ordinary real Lebesgue measure.
  have hvol :
      (∫⁻ u : Fin 1 → ℝ, ENNReal.ofReal (genericRecoveryIntegrand γ t y r.1 s x r.2.1 (u default))) =
        ∫⁻ z, ENNReal.ofReal (genericRecoveryIntegrand γ t y r.1 s x r.2.1 z) :=
    (MeasurePreserving.lintegral_map_equiv (fun z =>
      ENNReal.ofReal (genericRecoveryIntegrand γ t y r.1 s x r.2.1 z)) _ hm).symm
  rw [hvol]
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (ae_of_all _ fun z => mul_nonneg (hpos r.1 s r.2.1 z x).le (Real.exp_pos _).le)).2 hi

private theorem weighted_past_map (γ : AppendixCExtension.Gamma)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (hcoc : ∀ r x s y t z : ℝ, genericCocycle γ r x s y + genericCocycle γ s y t z =
      genericCocycle γ r x t z)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (s x t y : ℝ) (q r : GenericRatioTime γ s t y) (hqr : q.1 ≤ r.1) :
    ((Q t y).toMeasure.withDensity (fun X => ENNReal.ofReal (genericRatioMartingale γ s x t y r X))).map
      (fun X (u : Set.Iic q.1) => X ⟨u.1, u.2.trans q.2.2.1.le⟩) =
    ENNReal.ofReal (Real.exp (genericCocycle γ t y s x)) • (Q s x).toMeasure.map
      (fun X (u : Set.Iic q.1) => X ⟨u.1, u.2.trans q.2.1.le⟩) := by
  classical
  let d := fun (X : BackwardPolymerPath t) (u : Set.Iic q.1) => X ⟨u.1, u.2.trans q.2.2.1.le⟩
  let e := fun (X : BackwardPolymerPath s) (u : Set.Iic q.1) => X ⟨u.1, u.2.trans q.2.1.le⟩
  let W := (Q t y).toMeasure.withDensity
    (fun X => ENNReal.ofReal (genericRatioMartingale γ s x t y r X))
  let c := ENNReal.ofReal (Real.exp (genericCocycle γ t y s x))
  have hd : Measurable d := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have he : Measurable e := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  change W.map d = c • (Q s x).toMeasure.map e
  -- Equality on finite cylinders determines the two laws on the complete past.
  let P := fun F : Finset (Set.Iic q.1) => (c • (Q s x).toMeasure.map e).map F.restrict
  have : IsFiniteMeasure (c • (Q s x).toMeasure.map e) :=
    ((Q s x).toMeasure.map e).smul_finite (by simp [c])
  have hP : IsProjectiveLimit (c • (Q s x).toMeasure.map e) P := fun _ => rfl
  refine IsProjectiveLimit.unique (P := P) (fun F => ?_) hP
  -- Adjoin r to the cylinder times and sort them, with r at the end.
  let j := fun u : Set.Iic q.1 => (⟨u.1, u.2.trans hqr⟩ : Set.Iic r.1)
  let R : Set.Iic r.1 := ⟨r.1, le_rfl⟩
  let C := insert R (F.image j)
  have hRC : R ∈ C := Finset.mem_insert_self _ _
  have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨_, hRC⟩
  let n := C.card - 1
  have hcard : C.card = n + 1 := by omega
  let σ := C.orderIsoOfFin hcard
  let a := fun i : Fin (n + 1) => (σ i).1.1
  have ha : StrictMono a := σ.strictMono
  have hlast : a (Fin.last n) = r.1 := by
    apply le_antisymm (σ (Fin.last n)).1.2
    have htop := σ.monotone (Fin.le_last (σ.symm ⟨R, hRC⟩))
    rw [σ.apply_symm_apply] at htop
    exact htop
  have hmesh := weighted_mesh_map γ hpos hcoc Q hQ s x t y r a ha hlast
  let dt := fun (X : BackwardPolymerPath t) (i : Fin (n + 1)) =>
    X ⟨a i, (ha.monotone (Fin.le_last i)).trans (hlast.le.trans r.2.2.1.le)⟩
  let es := fun (X : BackwardPolymerPath s) (i : Fin (n + 1)) =>
    X ⟨a i, (ha.monotone (Fin.le_last i)).trans (hlast.le.trans r.2.1.le)⟩
  have hdt : Measurable dt := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hes : Measurable es := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  let k := fun u : F => σ.symm ⟨j u.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem j u.2)⟩
  let p := fun (z : Fin (n + 1) → ℝ) (u : F) => z (k u)
  have hp : Measurable p := Measurable.of_eval fun _ => measurable_pi_apply _
  -- Project away r and compare on the original cylinder. The numerator law
  -- supplies the integrated Chapman–Kolmogorov step by consistency of its meshes.
  change W.map dt = c • (Q s x).toMeasure.map es at hmesh
  have hproj := congrArg (Measure.map p) hmesh
  rw [Measure.map_smul c hp.aemeasurable, Measure.map_map hp hdt, Measure.map_map hp hes] at hproj
  have hdproj : p ∘ dt = F.restrict ∘ d := by
    funext X u
    simp [p, dt, a, k, j, d, Finset.restrict]
  have heproj : p ∘ es = F.restrict ∘ e := by
    funext X u
    simp [p, es, a, k, j, e, Finset.restrict]
  rw [hdproj, heproj] at hproj
  simpa only [P, Measure.map_smul c (Finset.measurable_restrict F).aemeasurable,
    Measure.map_map (Finset.measurable_restrict F) hd,
    Measure.map_map (Finset.measurable_restrict F) he] using hproj

/-- The weighted cylinder identity and its extension to the full earlier past
are the derivation used to prove the almost-sure limit asserted in `eq:polyMG`. -/
private theorem condExp_genericRatioMartingale (γ : AppendixCExtension.Gamma)
    (hpos : ∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt)
    (hcoc : ∀ r x s y t z : ℝ, genericCocycle γ r x s y + genericCocycle γ s y t z =
      genericCocycle γ r x t z)
    (Q : GenericPolymerFamily) (hQ : is_generic_polymer_family γ Q)
    (s x t y : ℝ) (q r : GenericRatioTime γ s t y) (hqr : q.1 ≤ r.1)
    (hq : Integrable (genericRatioMartingale γ s x t y q) (Q t y).toMeasure)
    (hr : Integrable (genericRatioMartingale γ s x t y r) (Q t y).toMeasure) :
    (Q t y).toMeasure[genericRatioMartingale γ s x t y r |
      genericPolymerPast t q.1 q.2.2.1.le] =ᵐ[(Q t y).toMeasure]
        genericRatioMartingale γ s x t y q := by
  let d := fun (X : BackwardPolymerPath t) (u : Set.Iic q.1) => X ⟨u.1, u.2.trans q.2.2.1.le⟩
  have hd : Measurable d := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hm : genericPolymerPast t q.1 q.2.2.1.le ≤ (inferInstance : MeasurableSpace (BackwardPolymerPath t)) := hd.comap_le
  have hqm : Measurable[genericPolymerPast t q.1 q.2.2.1.le]
      (genericRatioMartingale γ s x t y q) := by
    have heval : Measurable[genericPolymerPast t q.1 q.2.2.1.le]
        (fun X : BackwardPolymerPath t => X ⟨q.1, q.2.2.1.le⟩) :=
      (measurable_pi_apply (⟨q.1, le_rfl⟩ : Set.Iic q.1)).comp (comap_measurable d)
    exact (continuous_genericPointRatio γ s x t y).measurable.comp
      ((measurable_const (a := q)).prodMk heval)
  have hmap := (weighted_past_map γ hpos hcoc Q hQ s x t y q q le_rfl).trans
    (weighted_past_map γ hpos hcoc Q hQ s x t y q r hqr).symm
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hr (fun _ _ _ => hq.integrableOn)
    (fun S hS _ => ?_) hqm.aestronglyMeasurable
  -- Every earlier-past event is pulled back from the coordinate space.
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  have htest := congrArg (fun m : Measure (Set.Iic q.1 → ℝ) => m A) hmap
  rw [Measure.map_apply hd hA, Measure.map_apply hd hA,
    withDensity_apply _ (hd hA), withDensity_apply _ (hd hA)] at htest
  change (∫ X in d ⁻¹' A, genericRatioMartingale γ s x t y q X ∂(Q t y).toMeasure) =
    ∫ X in d ⁻¹' A, genericRatioMartingale γ s x t y r X ∂(Q t y).toMeasure
  have hnonneg (v : GenericRatioTime γ s t y) :
      0 ≤ᵐ[(Q t y).toMeasure.restrict (d ⁻¹' A)] genericRatioMartingale γ s x t y v :=
    ae_of_all _ fun X => pointRatio_nonneg γ hpos s x t y v (X ⟨v.1, v.2.2.1.le⟩)
  rw [integral_eq_lintegral_of_nonneg_ae (hnonneg q) hq.restrict.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hnonneg r) hr.restrict.aestronglyMeasurable, htest]

private theorem genericPolymerPast_mono (t : ℝ) {q r : ℝ}
    (hqr : q ≤ r) (hrt : r ≤ t) :
    genericPolymerPast t q (hqr.trans hrt) ≤ genericPolymerPast t r hrt := by
  let shift := fun (X : Set.Iic r → ℝ) (u : Set.Iic q) => X ⟨u.1, u.2.trans hqr⟩
  exact MeasurableSpace.comap_le_comap_of_eq_comp shift
    (Measurable.of_eval fun _ => measurable_pi_apply _) rfl

set_option linter.unusedVariables false in
/-- The generic Green ratio has the almost-sure limit asserted in `eq:polyMG`.
The L¹ convergence here is the additional frozen conclusion supplied by
`tendsto_reverse_condExp_real_of_continuous` from KM-PROVE-MAIN-REVERSE-CE;
the proof also uses `stationary_extension_properties_provider` from
KM-PROVE-MAIN-EXTENSION. -/
theorem generic_ratio_martingale_convergence_provider_of_deps
    (h_stationary_extension_properties_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      (∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
        (∀ r x s y t z : ℝ,
          genericCocycle γ r x s y + genericCocycle γ s y t z =
            genericCocycle γ r x t z) ∧
        (∀ (s x r t y : ℝ) (hrt : r < t),
          Integrable (genericRecoveryIntegrand γ s x r t y hrt) volume ∧
          Real.exp (genericCocycle γ s x t y) =
            ∫ z, genericRecoveryIntegrand γ s x r t y hrt z) ∧
        ∀ t : ℝ, genericProfile γ t ∈ GreensCDRP.cicm ∧ genericProfile γ t 0 = 1) ∧
      ∀ t : ℝ, Measure.map (fun γ => genericProfile γ t) ν =
        Measure.map (fun f : AppendixCExtension.State => f.1.1) P)
    (h_tendsto_reverse_condExp_real_of_continuous :
      ∀ {Ω : Type} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T : ℝ) (ℱ : Set.Iic T → MeasurableSpace Ω)
    (hmono : Monotone ℱ) (hle : ∀ r, ℱ r ≤ mΩ)
    (Y : Ω → ℝ) (hY : Integrable Y μ)
      (M : Set.Iic T → Ω → ℝ)
    (hM : ∀ r, M r =ᵐ[μ] μ[Y | ℱ r])
    (hc : ∀ᵐ ω ∂μ, Continuous (fun r => M r ω)),
      ∃ L : Ω → ℝ, Integrable L μ ∧
        (∀ᵐ ω ∂μ, Tendsto (fun r => M r ω)
          (Filter.comap (fun r : Set.Iic T => r.1) atBot) (𝓝 (L ω))) ∧
        (∀ r, Integrable (fun ω => |M r ω - L ω|) μ) ∧
        Tendsto (fun r => ∫ ω, |M r ω - L ω| ∂μ)
          (Filter.comap (fun r : Set.Iic T => r.1) atBot) (𝓝 0))
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ s x t y : ℝ,
          (∀ r : GenericRatioTime γ s t y,
            Integrable (genericRatioMartingale γ s x t y r) (Q t y).toMeasure) ∧
          (∀ q r : GenericRatioTime γ s t y, q.1 ≤ r.1 →
            (Q t y).toMeasure[genericRatioMartingale γ s x t y r |
              genericPolymerPast t q.1 q.2.2.1.le] =ᵐ[(Q t y).toMeasure]
                genericRatioMartingale γ s x t y q) ∧
          ∃ L : BackwardPolymerPath t → ℝ,
            Integrable L (Q t y).toMeasure ∧
            (∀ᵐ X ∂(Q t y).toMeasure,
              Tendsto (fun r => genericRatioMartingale γ s x t y r X)
                (genericRatioTimeFilter γ s t y) (𝓝 (L X))) ∧
            (∀ r : GenericRatioTime γ s t y,
              Integrable (fun X => |genericRatioMartingale γ s x t y r X - L X|)
                (Q t y).toMeasure) ∧
            Tendsto (fun r => ∫ X, |genericRatioMartingale γ s x t y r X - L X|
              ∂(Q t y).toMeasure) (genericRatioTimeFilter γ s t y) (𝓝 0) := by
  -- Fix the simultaneous extension event for positivity, cocycle and recovery.
  obtain ⟨⟨E, hE, hνE, hEprops⟩, _⟩ := h_stationary_extension_properties_provider M P hP ν hν
  refine ⟨E, hE, hνE, fun γ hγ => ?_⟩
  obtain ⟨hpos, hcoc, hrec, _⟩ := hEprops γ hγ
  refine ⟨hpos, fun Q hQ s x t y => ?_⟩
  -- Cancel the one-time density, then extend the mesh identity to the past.
  have hI := integrable_genericRatioMartingale γ hpos
    (fun s x r t y hrt => (hrec s x r t y hrt).1) Q hQ s x t y
  have hCE := fun (q r : GenericRatioTime γ s t y) (hqr : q.1 ≤ r.1) =>
    condExp_genericRatioMartingale γ hpos hcoc Q hQ s x t y q r hqr (hI q) (hI r)
  refine ⟨hI, hCE, ?_⟩
  -- All earlier ratios are conditional expectations of the ratio at a single cut.
  let T := min s t - 1
  have hTs : T < s := (sub_lt_self _ zero_lt_one).trans_le (min_le_left s t)
  have hTt : T < t := (sub_lt_self _ zero_lt_one).trans_le (min_le_right s t)
  let i := fun r : Set.Iic T =>
    (⟨r.1, r.2.trans_lt hTs, r.2.trans_lt hTt, fun h z => hpos r.1 t h z y⟩ :
      GenericRatioTime γ s t y)
  let ℱ := fun r : Set.Iic T => genericPolymerPast t r.1 (r.2.trans hTt.le)
  have hmono : Monotone ℱ := fun _ r hqr =>
    genericPolymerPast_mono t hqr (r.2.trans hTt.le)
  have hle : ∀ r, ℱ r ≤ (inferInstance : MeasurableSpace (BackwardPolymerPath t)) := fun r =>
    (Measurable.of_eval fun u : Set.Iic r.1 =>
      ContinuousMap.measurable_eval (⟨u.1, u.2.trans (r.2.trans hTt.le)⟩ : Set.Iic t)).comap_le
  let rT : Set.Iic T := ⟨T, le_rfl⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  obtain ⟨L, hL, hAS, _, hL1⟩ := h_tendsto_reverse_condExp_real_of_continuous
    (Q t y).toMeasure T ℱ hmono hle _ (hI (i rT))
      (fun r => genericRatioMartingale γ s x t y (i r))
      (fun r => (hCE (i r) (i rT) r.2).symm)
      (ae_of_all _ fun X => (continuous_genericRatioMartingale γ s x t y X).comp hi)
  -- The full ratio-time filter is eventually in the earlier half-line.
  let j := fun r : GenericRatioTime γ s t y => (⟨min r.1 T, min_le_right _ _⟩ : Set.Iic T)
  have hj_eq : (fun r => i (j r)) =ᶠ[genericRatioTimeFilter γ s t y] id := by
    have hcut : ∀ᶠ r : GenericRatioTime γ s t y in genericRatioTimeFilter γ s t y, r.1 ≤ T :=
      tendsto_comap.eventually (eventually_le_atBot T)
    filter_upwards [hcut] with r hr
    exact Subtype.ext (min_eq_left hr)
  have hj : Tendsto j (genericRatioTimeFilter γ s t y)
      (Filter.comap (fun r : Set.Iic T => r.1) atBot) := by
    rw [tendsto_comap_iff]
    exact tendsto_comap.congr' (hj_eq.symm.fun_comp Subtype.val)
  refine ⟨L, hL, ?_, fun r => ((hI r).sub hL).abs, ?_⟩
  · filter_upwards [hAS] with X hX
    exact (hX.comp hj).congr'
      (hj_eq.fun_comp (fun r => genericRatioMartingale γ s x t y r X))
  · exact (hL1.comp hj).congr' (hj_eq.fun_comp (fun r =>
      ∫ X, |genericRatioMartingale γ s x t y r X - L X| ∂(Q t y).toMeasure))

/-- The generic Green ratio convergence theorem in `eq:polyMG`, using the
stationary extension properties and reverse conditional expectation convergence. -/
theorem generic_ratio_martingale_convergence_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      (∀ (r t : ℝ) (hrt : r < t) (z y : ℝ), 0 < genericGreen γ r z t y hrt) ∧
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
        ∀ s x t y : ℝ,
          (∀ r : GenericRatioTime γ s t y,
            Integrable (genericRatioMartingale γ s x t y r) (Q t y).toMeasure) ∧
          (∀ q r : GenericRatioTime γ s t y, q.1 ≤ r.1 →
            (Q t y).toMeasure[genericRatioMartingale γ s x t y r |
              genericPolymerPast t q.1 q.2.2.1.le] =ᵐ[(Q t y).toMeasure]
                genericRatioMartingale γ s x t y q) ∧
          ∃ L : BackwardPolymerPath t → ℝ,
            Integrable L (Q t y).toMeasure ∧
            (∀ᵐ X ∂(Q t y).toMeasure,
              Tendsto (fun r => genericRatioMartingale γ s x t y r X)
                (genericRatioTimeFilter γ s t y) (𝓝 (L X))) ∧
            (∀ r : GenericRatioTime γ s t y,
              Integrable (fun X => |genericRatioMartingale γ s x t y r X - L X|)
                (Q t y).toMeasure) ∧
            Tendsto (fun r => ∫ X, |genericRatioMartingale γ s x t y r X - L X|
              ∂(Q t y).toMeasure) (genericRatioTimeFilter γ s t y) (𝓝 0) := by
  exact generic_ratio_martingale_convergence_provider_of_deps
    stationary_extension_properties_provider
    tendsto_reverse_condExp_real_of_continuous
    M P hP ν hν

end KPZErgodicity

end
