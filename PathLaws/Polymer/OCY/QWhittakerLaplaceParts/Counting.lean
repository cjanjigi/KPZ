module

public import PathLaws.Measure.ComplexFredholmSeries
public import PathLaws.LastPassage.BrownianFredholmConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
import all PathLaws.Measure.ComplexFredholmSeries
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorBounds
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.OpenMoment
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringShift
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringRecurrence
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringBounds
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringInduction

@[expose] public section

section
open MeasureTheory Finset
open KPZErgodicity.GridTail
open scoped BigOperators

noncomputable section

private theorem measure_pi_count {m : ℕ} :
    (Measure.pi fun _ : Fin m => (Measure.count : Measure ℕ)) = Measure.count := by
  apply Measure.ext_of_singleton
  intro n
  have h : ({n} : Set (Fin m → ℕ)) = Set.univ.pi (fun i => {n i}) := by
    ext x
    simp [funext_iff]
  rw [h, Measure.pi_pi, ← h]
  simp

/-- Split the discrete Fredholm coefficient of BCF `fredexpabove` into
the absolutely integrable fixed counting-index slices. -/
private theorem fredholm_counting_slices {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : (ℕ × X) → (ℕ × X) → ℂ) (m : ℕ)
    (h : Integrable (fredholmIntegrand K m) (Measure.pi fun _ => Measure.count.prod μ)) :
    let F := fun (n : Fin m → ℕ) (x : Fin m → X) =>
      fredholmIntegrand K m (fun i => (n i, x i))
    (∀ n, Integrable (F n) (Measure.pi fun _ => μ)) ∧
      (∫ y, ‖fredholmIntegrand K m y‖ ∂(Measure.pi fun _ => Measure.count.prod μ)) =
        (∑' n, ∫ x, ‖F n x‖ ∂(Measure.pi fun _ => μ)) ∧
      Summable (fun n => ∫ x, ‖F n x‖ ∂(Measure.pi fun _ => μ)) ∧
      (∫ y, fredholmIntegrand K m y ∂(Measure.pi fun _ => Measure.count.prod μ)) =
        ∑' n, ∫ x, F n x ∂(Measure.pi fun _ => μ) := by
  intro F
  let ν := Measure.pi fun _ : Fin m => μ
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℕ X (Fin m)
  have he : MeasurePreserving e (Measure.pi fun _ => Measure.count.prod μ)
      (Measure.count.prod ν) := by
    rw [← measure_pi_count]
    exact measurePreserving_arrowProdEquivProdArrow ℕ X (Fin m) (fun _ => Measure.count) (fun _ => μ)
  let f := fun p : (Fin m → ℕ) × (Fin m → X) => F p.1 p.2
  have hcomp : f ∘ e = fredholmIntegrand K m := rfl
  have hf : Integrable f (Measure.count.prod ν) :=
    (he.integrable_comp_emb e.measurableEmbedding).mp (hcomp ▸ h)
  have hnorm := ((integrable_prod_iff hf.aestronglyMeasurable).mp hf).2
  have hs : Summable (fun n => ∫ x, ‖F n x‖ ∂ν) := by
    apply (integrable_count_iff.mp hnorm).congr
    exact fun n => Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)
  have hinner := hf.integral_prod_left
  refine ⟨Measure.ae_count_iff.mp hf.prod_right_ae, ?_, hs, ?_⟩
  · rw [← hcomp]
    calc
      _ = (∫ p, ‖f p‖ ∂(Measure.count.prod ν)) := he.integral_comp' (fun p => ‖f p‖)
      _ = _ := by
        rw [integral_prod (fun p => ‖f p‖) hf.norm, integral_countable hnorm]
        simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, f, ν]
  rw [← hcomp]
  calc
    _ = (∫ p, f p ∂(Measure.count.prod ν)) := he.integral_comp' f
    _ = _ := ?_
  rw [integral_prod f hf, integral_countable hinner]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, f, ν]

/-- A rowwise sum of the discrete kernel in BCF `fredexpabove` can
be passed through the finite determinant and integrated over the counting index. -/
private theorem fredholm_counting_rows {X : Type*} (K : (ℕ × X) → (ℕ × X) → ℂ)
    (hK : ∀ n x n' y, K (n, x) (n', y) = K (n, x) (0, y))
    (hrow : ∀ x y, Integrable (fun n : ℕ => K (n, x) (0, y)) Measure.count)
    (m : ℕ) (x : Fin m → X) :
    let f := fun n : Fin m → ℕ => fredholmIntegrand K m (fun i => (n i, x i))
    Integrable f Measure.count ∧
      (∫ n, f n ∂Measure.count) =
        fredholmIntegrand (fun z w => ∑' n : ℕ, K (n, z) (0, w)) m x := by
  intro f
  rw [← measure_pi_count]
  have hf : f = fun n => ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℂ) * ∏ i, K (n i, x i) (0, x (σ i)) := by
    funext n
    change (Matrix.of (fun i j => K (n i, x i) (n j, x j))).det = _
    rw [← Matrix.det_transpose]
    simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply, hK]
  have hp (σ : Equiv.Perm (Fin m)) :
      Integrable (fun n : Fin m → ℕ =>
        (Equiv.Perm.sign σ : ℂ) * ∏ i, K (n i, x i) (0, x (σ i)))
        (Measure.pi fun _ => Measure.count) :=
    (Integrable.fintype_prod (fun i => hrow (x i) (x (σ i)))).const_mul _
  refine ⟨hf.symm ▸ integrable_finsetSum _ (fun σ _ => hp σ), ?_⟩
  rw [hf, integral_finsetSum _ (fun σ _ => hp σ), fredholmIntegrand, ← Matrix.det_transpose, Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i n => K (n, x i) (0, x (σ i)))]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [integral_countable (hrow (x i) (x (σ i)))]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rfl

/-- The Fredholm degree coefficient in BCF `fredexpabove` is preserved
when the counting index is summed into the rows of the kernel. -/
private theorem fredholm_counting_collapse {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : (ℕ × X) → (ℕ × X) → ℂ)
    (hK : ∀ n x n' y, K (n, x) (n', y) = K (n, x) (0, y))
    (hrow : ∀ x y, Integrable (fun n : ℕ => K (n, x) (0, y)) Measure.count)
    (h : FredholmSeries (Measure.count.prod μ) K) :
    let L := fun x y => ∑' n : ℕ, K (n, x) (0, y)
    ∃ hL : FredholmSeries μ L, fredholmDet μ L hL = fredholmDet (Measure.count.prod μ) K h := by
  intro L
  have hdegree (m : ℕ) :
      Integrable (fredholmIntegrand L m) (Measure.pi fun _ => μ) ∧
      (∫ x, fredholmIntegrand L m x ∂(Measure.pi fun _ => μ)) =
        ∫ y, fredholmIntegrand K m y ∂(Measure.pi fun _ => Measure.count.prod μ) := by
    let ν := Measure.pi fun _ : Fin m => μ
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℕ X (Fin m)
    have he : MeasurePreserving e (Measure.pi fun _ => Measure.count.prod μ)
        (Measure.count.prod ν) := by
      rw [← measure_pi_count]
      exact measurePreserving_arrowProdEquivProdArrow ℕ X (Fin m) (fun _ => Measure.count) (fun _ => μ)
    let F := fun p : (Fin m → ℕ) × (Fin m → X) =>
      fredholmIntegrand K m (fun i => (p.1 i, p.2 i))
    have hcomp : F ∘ e = fredholmIntegrand K m := rfl
    -- Separate the real contour coordinates from the counting coordinates.
    have hF : Integrable F (Measure.count.prod ν) :=
      (he.integrable_comp_emb e.measurableEmbedding).mp (hcomp ▸ h.integrable m)
    have hinner : (fun x => ∫ n, F (n, x) ∂Measure.count) = fredholmIntegrand L m :=
      funext fun x => (fredholm_counting_rows K hK hrow m x).2
    have hi := hF.swap.integral_prod_left
    -- Integrate the determinant permutation by permutation over the counting variables.
    refine ⟨hinner ▸ hi, ?_⟩
    calc
      _ = (∫ x, ∫ n, F (n, x) ∂Measure.count ∂ν) := by rw [hinner]
      _ = (∫ p, F p ∂(Measure.count.prod ν)) := (integral_prod_symm F hF).symm
      _ = _ := by rw [← hcomp]; exact (he.integral_comp' F).symm
  have hL : FredholmSeries μ L :=
    ⟨fun m => (hdegree m).1, h.summable.congr fun m => by rw [(hdegree m).2]⟩
  refine ⟨hL, ?_⟩
  unfold fredholmDet
  exact tsum_congr fun m => congrArg ((m.factorial : ℂ)⁻¹ * ·) (hdegree m).2

/-- The Hadamard estimate in BCF `eq7.12` bounds the sum of the absolute
integrals over both the Fredholm size and the individual counting indices. -/
private theorem summable_fredholm_counting_integrals {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : (ℕ × X) → (ℕ × X) → ℂ)
    (hK : Measurable (fun p : (ℕ × X) × (ℕ × X) => K p.1 p.2))
    (g : ℕ × X → ℝ) (hg : Integrable g (Measure.count.prod μ))
    (hb : ∀ z w, ‖K z w‖ ≤ g z) :
    let F := fun p : Σ m : ℕ, Fin m → ℕ => fun x : Fin p.1 → X =>
      fredholmIntegrand K p.1 (fun i => (p.2 i, x i))
    (∀ p, Integrable (F p) (Measure.pi fun _ => μ)) ∧
      Summable (fun p => (∫ x, ‖F p x‖ ∂(Measure.pi fun _ => μ)) / (p.1.factorial : ℝ)) := by
  intro F
  let η : Measure (ℕ × X) := Measure.count.prod μ
  have h := fredholm_series_of_row_bound η K hK g hg hb
  have hgn (z : ℕ × X) : 0 ≤ g z := (norm_nonneg _).trans (hb z z)
  have hsplit (m : ℕ) := fredholm_counting_slices μ K m (h.integrable m)
  refine ⟨fun p => (hsplit p.1).1 p.2, ?_⟩
  let A : (Σ m : ℕ, Fin m → ℕ) → ℝ := fun p =>
    (∫ x, ‖F p x‖ ∂(Measure.pi fun _ => μ)) / (p.1.factorial : ℝ)
  change Summable A
  have hpos (p : Σ m : ℕ, Fin m → ℕ) : 0 ≤ A p :=
    div_nonneg (integral_nonneg fun _ => norm_nonneg _) (Nat.cast_nonneg _)
  apply (summable_sigma_of_nonneg hpos).mpr
  constructor
  · intro m
    change Summable (fun n => (∫ x, ‖F ⟨m, n⟩ x‖ ∂(Measure.pi fun _ => μ)) / (m.factorial : ℝ))
    exact (hsplit m).2.2.1.div_const (m.factorial : ℝ)
  · apply (PathLaws.summable_fredholm_hadamard _ (integral_nonneg hgn)).of_nonneg_of_le
    · exact fun m => tsum_nonneg fun n => hpos ⟨m, n⟩
    · intro m
      dsimp only [A]
      rw [tsum_div_const]
      change (∑' n, ∫ x, ‖F ⟨m, n⟩ x‖ ∂(Measure.pi fun _ => μ)) / (m.factorial : ℝ) ≤ _
      rw [← (hsplit m).2.1]
      have he := row_envelope_integral η g hg hgn m
      rw [← he.2]
      refine div_le_div_of_nonneg_right
        (integral_mono ((h.integrable m).norm) he.1 fun z => ?_) (by positivity)
      exact norm_fredholmIntegrand_le K g m z (fun i j => hb (z i) (z j))

end
end

section
open Complex MeasureTheory Finset Function
open scoped Topology BigOperators
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private def vAbg (q : QParameter) (f : ℂ → ℂ) (a : ℝ) (ζ : ℂ) (x y : ℕ × ℝ) :=
  ζ ^ (x.1 + 1) * vRow q f a (x.1 + 1) x.2 *
    ((q.1 : ℂ) ^ (x.1 + 1) * vPoint a x.2 - vPoint a y.2)⁻¹

private theorem vAbg_measurable (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : ℝ) (ζ : ℂ) :
    Measurable (fun p : (ℕ × ℝ) × (ℕ × ℝ) => vAbg q (vBody N q γ) a ζ p.1 p.2) := by
  have hm : Measurable fun p : ℕ × (ℝ × ℝ) => vAbg q (vBody N q γ) a ζ (p.1, p.2.1) (0, p.2.2) := by
    apply measurable_from_prod_countable_right
    intro n
    have hw : Measurable (fun p : ℝ × ℝ => vPoint a p.1) := (vPoint_continuous a).measurable.comp measurable_fst
    have hw' : Measurable (fun p : ℝ × ℝ => vPoint a p.2) := (vPoint_continuous a).measurable.comp measurable_snd
    have ht : Measurable (fun p : ℝ × ℝ => vTangent p.1) := (measurable_qLaplaceContour 0).snd.comp measurable_fst
    have hp := Finset.measurable_prod (range (n+1)) fun l _ =>
      (measurable_vBody N q γ).comp (hw.const_mul ((q.1 : ℂ) ^ l))
    exact (((ht.div_const vC).mul hp).const_mul (ζ ^ (n+1))).mul ((hw.const_mul ((q.1 : ℂ) ^ (n+1))).sub hw').inv
  exact hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))

-- BCF `eq7.12`: the live kernel bound feeds the residue calculation; the first factor controls the whole integral in the real coordinate.
private theorem vAbg_bound (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : VVertex) (ζ : ℂ) (hζ : ‖ζ‖ < oneGap a.1 ^ (N+1)) :
    ∃ g : ℕ × ℝ → ℝ, Integrable g (Measure.count.prod volume) ∧
      (∀ t, Integrable (fun n => g (n,t)) Measure.count) ∧
      ∀ x y, ‖vAbg q (vBody N q γ) a.1 ζ x y‖ ≤ g x := by
  let d := (a.1 - q.1 * a.1) * Real.tan φ / (1 + Real.tan φ)
  have hd : 0 < d := div_pos (mul_pos (sub_pos.mpr
    (mul_lt_of_lt_one_left a.2.1 q.2.2)) tan_φ_pos) (by positivity [tan_φ_pos])
  let B := ‖ζ‖ / oneGap a.1 ^ (N+1)
  have hB₀ : 0 ≤ B := by unfold B; positivity [oneGap_pos a]
  have hB : B < 1 := (div_lt_one (pow_pos (oneGap_pos a) _)).mpr hζ
  have hc : Integrable (fun n : ℕ => B ^ n) Measure.count := by
    apply integrable_count_iff.mpr
    exact (summable_geometric_of_lt_one hB₀ hB).congr fun n =>
      (Real.norm_of_nonneg (pow_nonneg hB₀ n)).symm
  let G := fun t => ‖vForm (vBody N q γ) a.1 t‖ * (‖ζ‖ / ‖vC‖ / d)
  have hG : Integrable G := (integrable_vBody N q γ a).norm.mul_const _
  refine ⟨fun x => B ^ x.1 * G x.2, hc.mul_prod hG, fun t => hc.mul_const (G t), ?_⟩
  rintro ⟨n,t⟩ ⟨m,u⟩
  -- The margin of every string endpoint is at most q times the base margin.
  have hgap : d ≤ ‖(q.1 : ℂ) ^ (n+1) * vPoint a.1 t - vPoint a.1 u‖ := by
    have h := sectorMargin_sub_le (vPoint a.1 u) ((q.1 : ℂ) ^ (n+1) * vPoint a.1 t)
    rw [norm_sub_rev, vString_margin, ray_margin] at h
    have hq : q.1 ^ (n+1) ≤ q.1 := by
      rw [pow_succ]
      exact mul_le_of_le_one_left q.2.1.le (pow_le_one₀ q.2.1.le q.2.2.le)
    apply (div_le_iff₀ (by positivity [tan_φ_pos] : 0 < 1 + Real.tan φ)).mpr
    linarith only [h, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq a.2.1.le) tan_φ_pos.le]
  have htail : (∏ l ∈ range n, ‖vBody N q γ ((q.1 : ℂ) ^ (l+1) * vPoint a.1 t)‖) ≤
      (1 / oneGap a.1 ^ (N+1)) ^ n := by
    rw [← card_range n, ← prod_const, card_range]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro l _
    rw [vContract]
    apply (vBody_bound N q γ a _ _ (mul_pos (pow_pos q.2.1 _) a.2.1)
      (mul_le_of_le_one_left a.2.1.le (pow_le_one₀ q.2.1.le q.2.2.le))).trans
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_pos (mul_pos γ.2 (sub_pos.mpr q.2.2)) cos_φ_pos).le) (abs_nonneg _)))
      (pow_pos (oneGap_pos a) _).le
  simp only [vAbg, vRow, prod_range_succ', pow_zero, one_mul, norm_mul, norm_div,
    norm_pow, norm_prod, norm_inv]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right htail (norm_nonneg _)) (by positivity)) (by positivity))
    (inv_anti₀ hd hgap) (by positivity) (by positivity [oneGap_pos a])).trans
  simp only [G, vForm, norm_mul, B, pow_succ ‖ζ‖ n, div_eq_mul_inv]
  exact le_of_eq (by ring)

private abbrev VIndex := Σ m : ℕ, Fin m → ℕ
private def vDegree (p : VIndex) := ∑ i, (p.2 i + 1)

private theorem vAbg_slice (q : QParameter) (f : ℂ → ℂ) (a : ℝ) (ζ : ℂ)
    (m : ℕ) (n : Fin m → ℕ) (r : Fin m → ℝ) :
    fredholmIntegrand (vAbg q f a ζ) m (fun i => (n i, r i)) =
      ζ ^ vDegree ⟨m,n⟩ * vStrings q f a (fun i => n i + 1) r := by
  let w := fun i => vPoint a (r i)
  let d := fun i => ζ ^ (n i + 1) * vRow q f a (n i + 1) (r i)
  let M := stringCauchy (fun i => (q.1 : ℂ) ^ (n i + 1) * w i) w
  have h : (Matrix.of fun i j => vAbg q f a ζ (n i, r i) (n j, r j)) =
      Matrix.diagonal d * M := by
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  rw [fredholmIntegrand, h, Matrix.det_mul, Matrix.det_diagonal]
  simp only [d, prod_mul_distrib, prod_pow_eq_pow_sum, vDegree, vStrings, M, w]
  ring

-- Positive strings of total length k are the entire degree k fibre, including the empty tuple.
private theorem vFiber (k : ℕ) (J : VIndex → ℂ) :
    (∑' p : ↥(vDegree ⁻¹' ({k} : Set ℕ)), J p.1) =
      ∑ m ∈ range (k+1), ∑ n ∈ orderedLengths m k, J ⟨m, fun i => n i - 1⟩ := by
  let S := (range (k+1)).sigma (fun m => orderedLengths m k)
  have hm (p : VIndex) (hp : vDegree p = k) :
      (⟨p.1,fun i => p.2 i + 1⟩ : VIndex) ∈ S := by
    refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),
      vMem.mpr ⟨hp, fun _ => Nat.succ_pos _⟩⟩
    simpa only [vDegree, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] using (show p.1 ≤ vDegree p from by simp [vDegree, sum_add_distrib])
      |>.trans_eq hp
  have hn (p : VIndex) (hp : p ∈ S) : (fun i => p.2 i - 1 + 1) = p.2 := by
    funext i
    exact Nat.sub_add_cancel ((vMem.mp (mem_sigma.mp hp).2).2 i)
  let e : ↥(vDegree ⁻¹' ({k} : Set ℕ)) ≃ ↥S :=
    { toFun := fun p => ⟨_, hm p.1 p.2⟩
      invFun := fun p => ⟨⟨p.1.1, fun i => p.1.2 i - 1⟩, by
        change (∑ i, (p.1.2 i - 1 + 1)) = k
        exact (congrArg (fun f => ∑ i, f i) (hn _ p.2)).trans ((vMem.mp (mem_sigma.mp p.2).2).1)⟩
      left_inv := fun p => Subtype.ext (by simp)
      right_inv := fun p => Subtype.ext (congrArg (Sigma.mk p.1.1) (hn _ p.2)) }
  rw [sum_sigma', ← Finset.tsum_subtype S]
  exact (e.symm.tsum_eq fun p => J p.1).symm

-- BCF `eq7.12`: absolute summability of the live kernel permits summing the slices by total degree instead of determinant size.
private theorem vAbg_hasSum (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : VVertex) (ζ : ℂ) (hζ : ‖ζ‖ < oneGap a.1 ^ (N+1)) :
    let K := vAbg q (vBody N q γ) a.1 ζ
    let A := fun m => @vStrings m q (vBody N q γ) a.1
    (∀ k m n, n ∈ orderedLengths m k → Integrable (A m n)) ∧
    ∃ hK : FredholmSeries (Measure.count.prod volume) K,
      HasSum (fun k : ℕ => ζ ^ k * ∑ m ∈ range (k+1),
        (∑ n ∈ orderedLengths m k, ∫ r, A m n r) / (m.factorial : ℂ))
        (fredholmDet (Measure.count.prod volume) K hK) := by
  intro K A
  obtain ⟨g, hg, _, hb⟩ := vAbg_bound N q γ a ζ hζ
  have hm := vAbg_measurable N q γ a.1 ζ
  have hK := fredholm_series_of_row_bound (Measure.count.prod volume) K hm g hg hb
  have hi := summable_fredholm_counting_integrals volume K hm g hg hb
  refine ⟨fun k => (qWhittaker_moment_open_strings N k q γ a).1, hK, ?_⟩
  let J := fun p : VIndex => (p.1.factorial : ℂ)⁻¹ *
    ∫ x : Fin p.1 → ℝ, fredholmIntegrand K p.1 (fun i => (p.2 i, x i))
  have hs : Summable J := by
    refine Summable.of_norm_bounded hi.2 fun p => ?_
    rw [show J p = _ from rfl, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  have ht : HasSum J (fredholmDet (Measure.count.prod volume) K hK) := by
    apply hs.hasSum_iff.mpr
    rw [hs.tsum_sigma, fredholmDet]
    apply tsum_congr
    intro m
    rw [(fredholm_counting_slices volume K m (hK.integrable m)).2.2.2, ← tsum_mul_left]
    rfl
  refine (ht.tsum_fiberwise vDegree).congr_fun fun k => ?_
  rw [vFiber, mul_sum]
  apply sum_congr rfl
  intro m _
  rw [sum_div, mul_sum]
  apply sum_congr rfl
  intro n hn
  have he : (fun i => n i - 1 + 1) = n := funext fun i =>
    Nat.sub_add_cancel ((vMem.mp hn).2 i)
  simp only [J, K, vAbg_slice, vDegree, he, (vMem.mp hn).1, integral_const_mul, A]
  ring

private theorem vMoment_factor (q : QParameter) (x : ℝ) (k : ℕ) (Z : ℂ) :
    Complex.ofReal (((x : ℂ) ^ k / qPochhammer q q.1 k).re) *
        (qPochhammer q q.1 k * Z) = (x : ℂ) ^ k * Z := by
  let P := ∏ l ∈ range k, (1 - q.1 * q.1 ^ l)
  have hP : 0 < P := prod_pos fun l _ => sub_pos.mpr (by
    rw [← pow_succ']
    exact pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero _))
  have he : qPochhammer q q.1 k = (P : ℂ) := by
    simp only [qPochhammer, P, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [he, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_div,
    ← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hP.ne')]

/-- BCF `abgCor` and `fredexpabove`, with positive string lengths represented by successors.
The weighted strip argument replaces the compact-contour residue step in `mukprop`. -/
private theorem qWhittaker_abg_fredholm (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : VVertex) (ζ : Set.Iio (0 : ℝ)) (hζ : |ζ.1| < oneGap a.1 ^ (N+1)) :
    let K := vAbg q (vBody N q γ) a.1 ζ.1
    let L := fun x y => ∑' n : ℕ, K (n,x) (0,y)
    Integrable (qLaplaceTest N q ζ) (qWhittakerLaw N q γ) ∧
      (∀ x y, Summable fun n : ℕ => K (n,x) (0,y)) ∧
      ∃ hK : FredholmSeries (Measure.count.prod volume) K, ∃ hL : FredholmSeries volume L,
        fredholmDet volume L hL = fredholmDet (Measure.count.prod volume) K hK ∧
        fredholmDet volume L hL =
          Complex.ofReal (∫ lam, qLaplaceTest N q ζ lam ∂(qWhittakerLaw N q γ)) := by
  intro K L
  have hζ' : ‖(ζ.1 : ℂ)‖ < oneGap a.1 ^ (N+1) := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨_, hK, hs⟩ := vAbg_hasSum N q γ a ζ.1 hζ'
  obtain ⟨g, _, hg, hb⟩ := vAbg_bound N q γ a ζ.1 hζ'
  have hrow (x y : ℝ) : Integrable (fun n : ℕ => K (n,x) (0,y)) Measure.count :=
    (hg x).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun n => hb (n,x) (0,y))
  obtain ⟨hL, he⟩ := fredholm_counting_collapse volume K (fun _ _ _ _ => rfl) hrow hK
  obtain ⟨_, hi, ht⟩ := qLaplace_moment_series N q γ ζ
    (hζ.trans_le (pow_le_one₀ (oneGap_pos a).le (min_le_left _ _)))
  refine ⟨hi, fun x y => (integrable_count_iff.mp (hrow x y)).of_norm, hK, hL, he, ?_⟩
  rw [he]
  apply hs.unique
  refine (Complex.hasSum_ofReal.mpr ht).congr_fun fun k => ?_
  rw [Complex.ofReal_mul, ← (qWhittaker_moment_open_strings N k q γ a).2.2, vMoment_factor]

end
end
