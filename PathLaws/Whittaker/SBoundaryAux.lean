module

public import PathLaws.Whittaker.SMixedAux
public import PathLaws.Whittaker.CauchyAlgebra
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PathLaws.Whittaker.CauchyTrace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

open Filter MeasureTheory Set PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped InnerProductSpace ContDiff ENNReal Topology

namespace PathLaws.Whittaker

noncomputable section

private abbrev Input (N : ℕ) := TodaState (N + 1)
private def traceFiber (N : ℕ) (s : ℝ) (b : TodaState N) : Input N :=
  sliceTraceChart N (s, b)

private def traceFiberPerm (N : ℕ) (s : ℝ) (σ : Equiv.Perm (Fin (N + 2)))
    (b : TodaState N) : TodaState N :=
  fun j => traceFiber N s b (σ j.castSucc)

private theorem traceFiberPerm_row (N : ℕ) (s : ℝ) (σ : Equiv.Perm (Fin (N + 2)))
    (b : TodaState N) :
    traceFiber N s (traceFiberPerm N s σ b) = fun j => traceFiber N s b (σ j) := by
  let c : Input N := fun j => traceFiber N s b (σ j)
  have hs : trace c = s := (Equiv.sum_comp σ (traceFiber N s b)).trans (trace_sliceTraceChart N s b)
  have hl := hs
  rw [trace, Fin.sum_univ_castSucc] at hl
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have he : s - trace (traceFiberPerm N s σ b) = c (Fin.last (N + 1)) := by
      rw [show trace (traceFiberPerm N s σ b) = ∑ i : Fin (N + 1), c i.castSucc from rfl]
      linarith only [hl]
    simpa only [traceFiber, sliceTraceChart_apply, Fin.snoc_last, c] using he
  · simp [traceFiber, traceFiberPerm, sliceTraceChart_apply]

private theorem measurable_traceFiberPerm (N : ℕ) (σ : Equiv.Perm (Fin (N + 2))) :
    Measurable (fun p : ℝ × TodaState N => traceFiberPerm N p.1 σ p.2) :=
  Measurable.of_eval fun j => (measurable_pi_apply (σ j.castSucc)).comp (sliceTraceChart N).measurable

-- On a trace hyperplane, coordinate permutations preserve free-coordinate Lebesgue measure.
private theorem measurePreserving_traceFiberPerm (N : ℕ) (s : ℝ)
    (σ : Equiv.Perm (Fin (N + 2))) :
    MeasurePreserving (traceFiberPerm N s σ) volume volume := by
  let v : TodaState N := fun j => if σ j.castSucc = Fin.last (N + 1) then 1 else 0
  have hshift (t : ℝ) (b : TodaState N) :
      traceFiberPerm N t σ b = traceFiberPerm N 0 σ b + t • v := by
    funext j
    simp only [traceFiberPerm, traceFiber, sliceTraceChart_apply, Pi.add_apply, Pi.smul_apply, v,
      smul_eq_mul]
    refine Fin.lastCases ?_ (fun i => ?_) (σ j.castSucc)
    · simp
      ring
    · simp
  let P := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 2) => ℝ) σ.symm
  have hP : MeasurePreserving P volume volume := volume_measurePreserving_piCongrLeft _ _
  have hchart := measurePreserving_sliceTraceChart N
  have hconj := hchart.symm.comp (hP.comp hchart)
  have htotal : MeasurePreserving (fun p : ℝ × TodaState N =>
      (p.1, traceFiberPerm N p.1 σ p.2)) (volume.prod volume) (volume.prod volume) := by
    rw [Measure.volume_eq_prod] at hconj
    convert hconj using 1
    funext p
    apply (sliceTraceChart N).injective
    change traceFiber N p.1 (traceFiberPerm N p.1 σ p.2) =
      sliceTraceChart N ((sliceTraceChart N).symm (P (sliceTraceChart N p)))
    rw [MeasurableEquiv.apply_symm_apply, traceFiberPerm_row]
    funext j
    simpa [P, traceFiber] using
      (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => ℝ)
        (sliceTraceChart N p) (σ j)).symm
  have htranslate : MeasurePreserving (fun p : ℝ × TodaState N =>
      (p.1, p.2 + (-p.1) • v)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun t b => b + (-t) • v) (by fun_prop)
      (ae_of_all _ fun t => map_add_right_eq_self volume ((-t) • v))
  have hprod : MeasurePreserving (Prod.map (id : ℝ → ℝ) (traceFiberPerm N 0 σ))
      (volume.prod volume) (volume.prod volume) := by
    convert htranslate.comp htotal using 1
    funext p
    change (p.1, traceFiberPerm N 0 σ p.2) =
      (p.1, traceFiberPerm N p.1 σ p.2 + (-p.1) • v)
    rw [hshift p.1, neg_smul, add_neg_cancel_right]
  have hmeas (t : ℝ) : Measurable (traceFiberPerm N t σ) :=
    (measurable_traceFiberPerm N σ).comp (measurable_const.prodMk measurable_id)
  have hzero : MeasurePreserving (traceFiberPerm N 0 σ) volume volume := by
    refine ⟨hmeas 0, Measure.ext fun K hK => ?_⟩
    have hR := congrArg (fun μ : Measure (ℝ × TodaState N) => μ (Ioc 0 1 ×ˢ K)) hprod.map_eq
    rw [Measure.map_apply hprod.measurable (measurableSet_Ioc.prod hK)] at hR
    change (volume.prod volume) (Ioc 0 1 ×ˢ (traceFiberPerm N 0 σ ⁻¹' K)) =
      (volume.prod volume) (Ioc 0 1 ×ˢ K) at hR
    simpa [Measure.prod_prod, Measure.map_apply (hmeas 0) hK] using hR
  have h := (measurePreserving_add_right volume (s • v)).comp hzero
  exact h.congr (hmeas s) (.of_forall fun b => (hshift s b).symm)

private theorem traceFiber_continuous (N : ℕ) (s : ℝ) : Continuous (traceFiber N s) :=
  (continuous_sliceTraceChart N).comp (continuous_const.prodMk continuous_id)

private theorem vandermonde_perm {n : ℕ} (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    vandermonde (fun j => b (σ j)) = (σ.sign : ℝ) * vandermonde b := by
  have hdet (c : Fin n → ℝ) : (Matrix.vandermonde c).det = vandermonde c := by
    simp only [Matrix.det_vandermonde, vandermonde, Finset.filter_lt_eq_Ioi]
  rw [← hdet, ← hdet]
  exact Matrix.det_permute σ (Matrix.vandermonde b)

private theorem gammaProduct_first_perm {n m : ℕ} (α : ℝ) (b : Fin n → ℝ) (a : Fin m → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    gammaProduct α (fun j => b (σ j)) a = gammaProduct α b a := by
  unfold gammaProduct
  exact Equiv.prod_comp σ (fun i => ∏ j, Complex.Gamma ((α : ℂ) + Complex.I * ↑(b i - a j)))

private theorem rho_perm {N : ℕ} (b : Input N) (σ : Equiv.Perm (Fin (N + 2))) :
    rho (fun j => b (σ j)) = rho b := by
  let f (j k : Fin (N + 2)) := (Complex.Gamma (Complex.I * ↑(b j - b k)))⁻¹
  have hreindex : (∏ j, ∏ k ∈ Finset.univ.erase j, f (σ j) (σ k)) =
      ∏ j, ∏ k ∈ Finset.univ.erase j, f j k := by
    refine Fintype.prod_equiv σ _ _ fun j => ?_
    apply Finset.prod_equiv σ
    · intro k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact σ.injective.ne_iff.symm
    · intro k _
      rfl
  have h : sklyaninDensity (N + 1) (fun i => b (σ i)) = sklyaninDensity (N + 1) b := by
    unfold sklyaninDensity
    exact congrArg (fun p => _ * p) hreindex
  have hd := Complex.ofReal_injective (by simpa only [sklyanin_density_pair] using h)
  exact (div_left_inj' (by positivity : ((N + 2).factorial * (2 * Real.pi) ^ (N + 2) : ℝ) ≠ 0)).mp hd

private theorem vandermonde_mul_smoothFactor_perm {N : ℕ} (r : Input N → ℝ)
    (hr : ∀ b, rho b = vandermonde b ^ 2 * r b) (b : Input N)
    (σ : Equiv.Perm (Fin (N + 2))) :
    vandermonde (fun j => b (σ j)) * r (fun j => b (σ j)) =
      (σ.sign : ℝ) * (vandermonde b * r b) := by
  let c : Input N := fun j => b (σ j)
  have hv : vandermonde c = (σ.sign : ℝ) * vandermonde b := vandermonde_perm b σ
  have hs : (σ.sign : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (σ.sign) with h | h <;> simp [h]
  have h : vandermonde b ^ 2 * r c = vandermonde b ^ 2 * r b := by
    calc
      _ = vandermonde c ^ 2 * r c := by rw [hv, mul_pow, hs, one_mul]
      _ = rho c := (hr c).symm
      _ = rho b := rho_perm b σ
      _ = _ := hr b
  rw [hv, mul_assoc]
  by_cases hb : vandermonde b = 0
  · simp [hb]
  · rw [mul_left_cancel₀ (pow_ne_zero 2 hb) h]

/-- The smooth amplitude in Astra (15) with the two spectral tests included. -/
def slicePairAmplitude {N : ℕ} (r : TodaState (N + 1) → ℝ)
    (F G : TodaState (N + 1) → ℂ) (ε : ℝ) (a b : TodaState (N + 1)) : ℂ :=
  F a * star (G b) * ↑(vandermonde a * r a * (vandermonde b * r b)) *
    gammaProduct (ε + 1) b a

private def traceCauchy (ε x : ℝ) : ℂ := ((ε : ℂ) + Complex.I * ↑x)⁻¹

private theorem traceCauchy_continuous (ε : ℝ) (hε : 0 < ε) : Continuous (traceCauchy ε) := by
  have hz : Continuous (fun x : ℝ => (ε : ℂ) + Complex.I * ↑x) := by fun_prop
  exact hz.inv₀ fun x h => hε.ne' (by simpa [Complex.mul_re] using congrArg Complex.re h)

private theorem gammaProduct_recurrence {n m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (b : Fin n → ℝ) (a : Fin m → ℝ) :
    gammaProduct ε b a =
      gammaProduct (ε + 1) b a * (∏ j, ∏ k, traceCauchy ε (b j - a k)) := by
  unfold gammaProduct
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
  let z : ℂ := (ε : ℂ) + Complex.I * ↑(b j - a k)
  have hz : z ≠ 0 := fun h => hε.ne' (by simpa [z, Complex.mul_re] using congrArg Complex.re h)
  have he : (↑(ε + 1) : ℂ) + Complex.I * ↑(b j - a k) = z + 1 := by
    simp only [z, Complex.ofReal_add, Complex.ofReal_one]
    ring
  rw [traceCauchy, he, Complex.Gamma_add_one _ hz, mul_comm z, mul_assoc, mul_inv_cancel₀ hz, mul_one]

private theorem slicePairAmplitude_perm {N : ℕ} (r : Input N → ℝ)
    (hr : ∀ b, rho b = vandermonde b ^ 2 * r b) {F G : Input N → ℂ}
    (hG : spectralTest (N + 1) G) (ε : ℝ) (a b : Input N)
    (σ : Equiv.Perm (Fin (N + 2))) :
    slicePairAmplitude r F G ε a (fun j => b (σ j)) =
      (σ.sign : ℂ) * slicePairAmplitude r F G ε a b := by
  rw [slicePairAmplitude, hG.2.2 σ b, vandermonde_mul_smoothFactor_perm r hr b σ,
    gammaProduct_first_perm]
  simp only [slicePairAmplitude, Complex.ofReal_mul]
  push_cast
  ring

private theorem slicePairAmplitude_det {N : ℕ} (r : Input N → ℝ)
    (hr : ∀ b, rho b = vandermonde b ^ 2 * r b) (F G : Input N → ℂ) {ε : ℝ}
    (hε : 0 < ε) (a b : Input N) :
    F a * star (G b) * ↑(rho a * rho b) * gammaProduct ε b a =
      slicePairAmplitude r F G ε a b * (Matrix.of fun j k => traceCauchy ε (b k - a j)).det := by
  rw [show (Matrix.of fun j k => traceCauchy ε (b k - a j)).det = _ from
    cauchy_determinant (N + 2) a b ε hε, gammaProduct_recurrence hε, hr a, hr b]
  have hp : (∏ j, ∏ k, traceCauchy ε (b j - a k)) =
      (∏ j : Fin (N + 2), ∏ k : Fin (N + 2), ((ε : ℂ) + Complex.I * ↑(b k - a j)))⁻¹ := by
    simp only [traceCauchy, Finset.prod_inv_distrib]
    rw [Finset.prod_comm]
  rw [hp]
  unfold slicePairAmplitude
  push_cast
  ring

private theorem slicePair_section_support {N : ℕ} {G : Input N → ℂ}
    (hc : HasCompactSupport G) (s : ℝ) :
    HasCompactSupport (fun b : TodaState N => star (G (traceFiber N s b))) := by
  let down (a : Input N) : TodaState N := fun j => a j.castSucc
  have hdown : Continuous down := by unfold down; fun_prop
  refine (hc.image hdown).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ (hc.image hdown).isClosed
  intro b hb
  refine ⟨traceFiber N s b, subset_tsupport _ ?_, ?_⟩
  · exact fun h => hb (by simp [h])
  · funext j
    simp [down, traceFiber, sliceTraceChart_apply]

private def slicePairIdentity {N : ℕ} (r : Input N → ℝ) (F G : Input N → ℂ)
    (ε : ℝ) (a : Input N) (u : TodaState N) : ℂ :=
  let b := traceFiber N (trace a) u
  slicePairAmplitude r F G ε a b * ∏ j, traceCauchy ε (b j - a j)

/-- Joint continuity of the smooth Cauchy amplitude in Astra (15) for a
regulator clamped away from the Gamma poles. -/
theorem continuous_slicePairAmplitude {N : ℕ} {r : TodaState (N + 1) → ℝ}
    (hr : Continuous r) {F G : TodaState (N + 1) → ℂ} (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun q : ℝ × (TodaState (N + 1) × TodaState (N + 1)) =>
      slicePairAmplitude r F G (max q.1 (-1 / 2)) q.2.1 q.2.2) := by
  unfold slicePairAmplitude
  have hv : Continuous (fun a : Input N => vandermonde a * r a) := by
    apply Continuous.mul _ hr
    unfold vandermonde
    fun_prop
  have hl : Continuous (fun q : ℝ × (Input N × Input N) => vandermonde q.2.1 * r q.2.1) := hv.comp (continuous_fst.comp continuous_snd)
  have hh : Continuous (fun q : ℝ × (Input N × Input N) => vandermonde q.2.2 * r q.2.2) := hv.comp (continuous_snd.comp continuous_snd)
  refine (((hF.comp (continuous_fst.comp continuous_snd)).mul
    (hG.comp (continuous_snd.comp continuous_snd)).star).mul
    (Complex.continuous_ofReal.comp (hl.mul hh))).mul ?_
  unfold gammaProduct
  apply continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  let z (q : ℝ × (Input N × Input N)) : ℂ :=
    ↑(max q.1 (-1 / 2) + 1) + Complex.I * ↑(q.2.2 i - q.2.1 j)
  have hz : Continuous z := by unfold z; fun_prop
  refine continuousOn_univ.mp (contDiffOn_gamma_positive.continuousOn.comp hz.continuousOn
    (fun q _ => ?_))
  have h := le_max_right q.1 (-1 / 2 : ℝ)
  have hp : 0 < max q.1 (-1 / 2) + 1 := by linarith only [h]
  simpa [z, Complex.mul_re] using hp

private theorem slicePair_identity_continuous {N : ℕ} {r : Input N → ℝ}
    (hrS : Continuous r) (F G : Input N → ℂ) (hG : spectralTest (N + 1) G)
    (ε : ℝ) (hε : 0 < ε) (a : Input N) :
    Continuous (slicePairIdentity r F G ε a) := by
  let b := traceFiber N (trace a)
  have hb : Continuous b := traceFiber_continuous _ _
  have hC : Continuous (fun u : TodaState N => ∏ j, traceCauchy ε (b u j - a j)) :=
    continuous_finsetProd _ fun j _ => (traceCauchy_continuous ε hε).comp
      (((continuous_apply j).comp hb).sub continuous_const)
  -- The first test is evaluated at a fixed row in this section.
  have hA := (continuous_slicePairAmplitude hrS (continuous_const (y := F a)) hG.2.1.continuous).comp
    (continuous_const.prodMk (continuous_const.prodMk hb) :
      Continuous (fun u : TodaState N => (ε, a, b u)))
  have hm : max ε (-1 / 2) = ε := max_eq_left (by linarith only [hε])
  have he : (fun u => slicePairAmplitude r (fun _ => F a) G (max ε (-1 / 2)) a (b u)) =
      (fun u => slicePairAmplitude r F G ε a (b u)) := by
    rw [hm]
    rfl
  change Continuous (fun u => slicePairAmplitude r F G ε a (b u) *
    ∏ j, traceCauchy ε (b u j - a j))
  have hAc : Continuous (fun u => slicePairAmplitude r F G ε a (b u)) := he ▸ hA
  exact hAc.mul hC

private theorem slicePair_identity_section {N : ℕ} {r : Input N → ℝ}
    (hrS : Continuous r) (F G : Input N → ℂ) (hG : spectralTest (N + 1) G)
    (ε : ℝ) (hε : 0 < ε) (a : Input N) :
    Integrable (slicePairIdentity r F G ε a) := by
  apply (slicePair_identity_continuous hrS F G hG ε hε a).integrable_of_hasCompactSupport
  let b := traceFiber N (trace a)
  let A (u : TodaState N) := (↑(vandermonde a * r a * (vandermonde (b u) * r (b u))) : ℂ)
  have hs0 : HasCompactSupport (fun u : TodaState N => star (G (b u))) :=
    slicePair_section_support hG.1 (trace a)
  have hs1 : HasCompactSupport (fun u : TodaState N => F a * star (G (b u))) := hs0.mul_left
  have hs2 : HasCompactSupport (fun u : TodaState N => F a * star (G (b u)) * A u) := hs1.mul_right
  have hs3 : HasCompactSupport (fun u : TodaState N => (F a * star (G (b u)) * A u) *
      gammaProduct (ε + 1) (b u) a) := hs2.mul_right
  exact hs3.mul_right

/-- On each equal-trace fiber in Astra (19), the signed Cauchy terms in (14) give
the same integral after permuting the second row. -/
theorem slicePair_cauchy_section {N : ℕ} {r : TodaState (N + 1) → ℝ}
    (hrS : Continuous r) (hr : ∀ b, rho b = vandermonde b ^ 2 * r b)
    (F G : TodaState (N + 1) → ℂ) (hG : spectralTest (N + 1) G)
    (ε : ℝ) (hε : 0 < ε) (a : TodaState (N + 1)) :
    let b := fun u => equalTraceRow N a u
    let Q := fun u => F a * star (G (b u)) * ↑(rho a * rho (b u)) * gammaProduct ε (b u) a
    let C := fun u : TodaState N => slicePairAmplitude r F G ε a (b u) *
      ∏ j, ((ε : ℂ) + Complex.I * ↑(b u j - a j))⁻¹
    Integrable C ∧ Integrable Q ∧ (∫ u, Q u) = ((N + 2).factorial : ℂ) * ∫ u, C u := by
  let b := traceFiber N (trace a)
  have hb (u : TodaState N) : b u = equalTraceRow N a u := sliceTraceChart_apply N (trace a) u
  simp only [← hb]
  let C := fun u : TodaState N => slicePairAmplitude r F G ε a (b u) *
    ∏ j, traceCauchy ε (b u j - a j)
  have hC : Integrable C := slicePair_identity_section hrS F G hG ε hε a
  refine ⟨hC, ?_⟩
  have hterm (σ : Equiv.Perm (Fin (N + 2))) :
      (fun u => slicePairAmplitude r F G ε a (b u) *
        ((σ.sign : ℂ) * ∏ j, traceCauchy ε (b u (σ j) - a j))) =
      C ∘ traceFiberPerm N (trace a) σ := by
    funext u
    simp only [C, Function.comp_def, b, traceFiberPerm_row, slicePairAmplitude_perm r hr hG]
    ring
  have hmp (σ : Equiv.Perm (Fin (N + 2))) :=
    measurePreserving_traceFiberPerm N (trace a) σ
  have hleft (σ : Equiv.Perm (Fin (N + 2))) : Function.LeftInverse
      (traceFiberPerm N (trace a) σ.symm) (traceFiberPerm N (trace a) σ) := by
    intro u
    funext j
    rw [traceFiberPerm, traceFiberPerm_row]
    simp [traceFiber, sliceTraceChart_apply]
  have hinj (σ : Equiv.Perm (Fin (N + 2))) :
      MeasurableEmbedding (traceFiberPerm N (trace a) σ) :=
    (MeasurableEquiv.mk ⟨_, _, hleft σ, by simpa only [Equiv.symm_symm] using (hleft σ.symm).rightInverse⟩
      (hmp σ).measurable (hmp σ.symm).measurable).measurableEmbedding
  have hterm' (σ : Equiv.Perm (Fin (N + 2))) :
      (fun u => slicePairAmplitude r F G ε a (b u) *
        ((σ.sign : ℂ) * ∏ j, traceCauchy ε (b u j - a (σ j)))) =
      C ∘ traceFiberPerm N (trace a) σ.symm := by
    rw [← hterm σ.symm]
    funext u
    have hp := Equiv.prod_comp σ (fun j => traceCauchy ε (b u (σ.symm j) - a j))
    simp only [Equiv.symm_apply_apply] at hp
    rw [hp, show Equiv.Perm.sign σ.symm = σ.sign from Equiv.Perm.sign_inv σ]
  simp_rw [slicePairAmplitude_det r hr F G hε, Matrix.det_apply',
    Matrix.of_apply, Finset.mul_sum]
  have hi (σ : Equiv.Perm (Fin (N + 2))) : Integrable (fun u =>
      slicePairAmplitude r F G ε a (b u) *
        ((σ.sign : ℂ) * ∏ j, traceCauchy ε (b u j - a (σ j)))) := by
    rw [hterm']
    exact (hmp σ.symm).integrable_comp_of_integrable hC
  refine ⟨integrable_finsetSum _ (fun σ _ => hi σ), ?_⟩
  rw [integral_finsetSum _ (fun σ _ => hi σ)]
  simp_rw [hterm', Function.comp_def, fun σ => (hmp σ).integral_comp (hinj σ) C]
  change (∑ _ : Equiv.Perm (Fin (N + 2)), ∫ y, C y) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rfl

private def traceCauchyKernel (N : ℕ) (ε : ℝ) (d : TodaState N) : ℂ :=
  ∏ j, traceCauchy ε (traceFiber N 0 d j)

private theorem traceCauchyKernel_continuous (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (traceCauchyKernel N ε) := by
  unfold traceCauchyKernel
  exact continuous_finsetProd _ fun j _ =>
    (traceCauchy_continuous ε hε).comp ((continuous_apply j).comp (traceFiber_continuous N 0))

/-- Continuity of the positive-regulator Cauchy product on the trace-zero chart of Astra (18). -/
theorem continuous_trace_cauchy_kernel (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun d : TodaState N => ∏ j : Fin (N + 2),
      ((ε : ℂ) + Complex.I * ↑(Fin.snoc (α := fun _ => ℝ) d (-trace d) j))⁻¹) := by
  have he : traceCauchyKernel N ε = (fun d : TodaState N => ∏ j : Fin (N + 2),
      ((ε : ℂ) + Complex.I * ↑(Fin.snoc (α := fun _ => ℝ) d (-trace d) j))⁻¹) := by
    funext d
    simp only [traceCauchyKernel, traceFiber, sliceTraceChart_apply, zero_sub, traceCauchy]
  rw [← he]
  exact traceCauchyKernel_continuous N hε

private def omittedCauchyFactor (N : ℕ) (j : Fin (N + 2)) (d : TodaState N) : ℝ :=
  ∏ i : Fin (N + 1), ‖traceCauchy 1 (traceFiber N 0 d
    (Equiv.swap j (Fin.last (N + 1)) i.castSucc))‖ ^ (1 + ((N + 1 : ℕ) : ℝ)⁻¹)

-- In the trace-zero chart one may omit any coordinate. Omit the smallest
-- Cauchy factor and bound its power by the product of the remaining factors.
private theorem traceCauchyKernel_bound (N : ℕ) (d : TodaState N) :
    ‖traceCauchyKernel N 1 d‖ ≤ ∑ j, omittedCauchyFactor N j d := by
  let n : ℝ := (N + 1 : ℕ)
  have hn : 0 < n := by dsimp [n]; positivity
  let p : ℝ := 1 + n⁻¹
  let f : ℝ → ℝ := fun x => ‖traceCauchy 1 x‖
  let g := omittedCauchyFactor N
  let a (j : Fin (N + 2)) := f (traceFiber N 0 d j)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let σ := Equiv.swap j (Fin.last (N + 1))
  let P := ∏ i : Fin (N + 1), a (σ i.castSucc)
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hsplit : ‖traceCauchyKernel N 1 d‖ = P * a j := by
    rw [traceCauchyKernel, norm_prod]
    change (∏ i, a i) = _
    rw [← Equiv.prod_comp σ a, Fin.prod_univ_castSucc]
    simp [P, σ]
  have hminP : a j ^ (N + 1) ≤ P := by
    rw [← Fintype.card_fin (N + 1), ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hmin _ (Finset.mem_univ (σ i.castSucc))
  have hgj : g j d = P ^ p := Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) _
  have hgP : (g j d) ^ (N + 1) = P ^ (N + 2) := by
    rw [hgj, ← Real.rpow_mul_natCast hP, ← Real.rpow_natCast]
    congr 1
    have hn' : n ≠ 0 := hn.ne'
    change p * n = (N + 2 : ℕ)
    dsimp only [p]
    rw [add_mul, one_mul, inv_mul_cancel₀ hn']
    push_cast [n]
    ring
  have hle : ‖traceCauchyKernel N 1 d‖ ≤ g j d := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (by omega : N + 1 ≠ 0)).mp
    change ‖traceCauchyKernel N 1 d‖ ^ (N + 1) ≤ (g j d) ^ (N + 1)
    rw [hsplit, hgP, mul_pow, pow_succ P (N + 1)]
    exact mul_le_mul_of_nonneg_left hminP (pow_nonneg hP _)
  exact hle.trans (Finset.single_le_sum (f := fun j => g j d)
    (fun j _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hj)

private theorem integrable_traceCauchyKernel (N : ℕ) : Integrable (traceCauchyKernel N 1) := by
  let n : ℝ := (N + 1 : ℕ)
  have hn : 0 < n := by dsimp [n]; positivity
  let p : ℝ := 1 + n⁻¹
  let f : ℝ → ℝ := fun x => ‖traceCauchy 1 x‖
  have hf : Integrable (fun x => f x ^ p) := by
    have hp : (Module.finrank ℝ ℝ : ℝ) < p := by
      simp only [Module.finrank_self, Nat.cast_one, p]
      linarith only [inv_pos.mpr hn]
    have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) hp
    refine hi.congr (.of_forall fun x => ?_)
    have hsq : ‖1 + Complex.I * (x : ℂ)‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, Real.norm_eq_abs, pow_two]
    change (1 + ‖x‖ ^ 2) ^ (-p / 2) = f x ^ p
    rw [← hsq, ← Real.rpow_natCast_mul (norm_nonneg _) 2]
    simp only [Nat.cast_ofNat, f, traceCauchy, Complex.ofReal_one, norm_inv, Real.inv_rpow (norm_nonneg _)]
    rw [← Real.rpow_neg (norm_nonneg _)]
    congr 1
    ring
  let g := omittedCauchyFactor N
  have hg (j : Fin (N + 2)) : Integrable (g j) := by
    have hi : Integrable (fun d : TodaState N => ∏ i, f (d i) ^ p) :=
      Integrable.fintype_prod fun _ => hf
    exact (measurePreserving_traceFiberPerm N 0 (Equiv.swap j (Fin.last (N + 1)))).integrable_comp_of_integrable hi
  refine (integrable_finsetSum _ (fun j (_ : j ∈ Finset.univ) => hg j)).mono'
    (traceCauchyKernel_continuous N zero_lt_one).aestronglyMeasurable (.of_forall fun d => ?_)
  exact traceCauchyKernel_bound N d

private theorem traceCauchyKernel_scale (N : ℕ) (ε : ℝ) (d : TodaState N) :
    traceCauchyKernel N ε (ε • d) = ((ε : ℂ)⁻¹) ^ (N + 2) * traceCauchyKernel N 1 d := by
  have hrow (j : Fin (N + 2)) : traceFiber N 0 (ε • d) j = ε * traceFiber N 0 d j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [traceFiber, sliceTraceChart_apply, trace, Finset.mul_sum]
    · simp [traceFiber, sliceTraceChart_apply]
  unfold traceCauchyKernel
  simp only [hrow, traceCauchy, Complex.ofReal_mul, Complex.ofReal_one]
  have hfactor (x : ℝ) :
      ((ε : ℂ) + Complex.I * (↑ε * ↑x))⁻¹ = (ε : ℂ)⁻¹ * (1 + Complex.I * ↑x)⁻¹ := by
    rw [← mul_inv, show (ε : ℂ) * (1 + Complex.I * ↑x) =
      (ε : ℂ) + Complex.I * (↑ε * ↑x) by ring]
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem integrable_traceCauchy_mul (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    {B : TodaState N → ℂ} (hc : Continuous B) {C : ℝ} (hb : ∀ d, ‖B d‖ ≤ C) :
    Integrable (fun d => B (ε • d) * traceCauchyKernel N 1 d) ∧
      Integrable (fun d => B d * traceCauchyKernel N ε d) := by
  have hsc : Continuous (fun d : TodaState N => ε • d) := continuous_const_smul ε
  have hi : Integrable (fun d => B (ε • d) * traceCauchyKernel N 1 d) :=
    ((integrable_traceCauchyKernel N).norm.const_mul C).mono'
      (((hc.comp hsc).mul (traceCauchyKernel_continuous N zero_lt_one)).aestronglyMeasurable)
      (.of_forall fun d => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  refine ⟨hi, (integrable_comp_smul_iff volume (fun d => B d * traceCauchyKernel N ε d) hε.ne').mp ?_⟩
  simpa only [traceCauchyKernel_scale, mul_left_comm (B _)] using
    hi.const_mul (((ε : ℂ)⁻¹) ^ (N + 2))

private theorem normalized_traceCauchy_integral_scale (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (B : TodaState N → ℂ) :
    (∫ d, B d * traceCauchyKernel N ε d) / Complex.Gamma ((N + 2 : ℝ) * ε : ℝ) =
      ((N + 2 : ℂ) / Complex.Gamma (((N + 2 : ℝ) * ε : ℝ) + 1)) *
        ∫ d, B (ε • d) * traceCauchyKernel N 1 d := by
  let f : TodaState N → ℂ := fun d => B d * traceCauchyKernel N ε d
  have h := Measure.integral_comp_smul_of_nonneg volume f ε (hR := hε.le)
  simp only [Module.finrank_pi, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow] at h
  have hL : (∫ d, f (ε • d)) = ((ε : ℂ)⁻¹) ^ (N + 2) *
      ∫ d, B (ε • d) * traceCauchyKernel N 1 d := by
    simp only [f, traceCauchyKernel_scale N ε, mul_left_comm (B _), integral_const_mul]
  rw [hL] at h
  let z : ℂ := ↑((N + 2 : ℝ) * ε)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [z]; positivity)
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hn : (N + 2 : ℂ) ≠ 0 := by exact_mod_cast (show N + 2 ≠ 0 by omega)
  have hg : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by dsimp [z]; positivity)
  have hv : (∫ d, f d) = (ε : ℂ)⁻¹ * ∫ d, B (ε • d) * traceCauchyKernel N 1 d := by
    apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hε'))
    rw [← h, pow_succ _ (N + 1), mul_assoc, inv_pow]
  change (∫ d, f d) / Complex.Gamma z =
    (N + 2 : ℂ) / Complex.Gamma (z + 1) * ∫ d, B (ε • d) * traceCauchyKernel N 1 d
  rw [hv, Complex.Gamma_add_one z hz]
  simp only [z, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  field_simp

private theorem traceCauchy_integral_tendsto (N : ℕ) (B : ℝ × TodaState N → ℂ)
    (hB : ContinuousAt B (0, 0))
    (hm : ∀ ε > 0, Continuous (fun d => B (ε, d)))
    (hb : ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ d, ‖B (ε, d)‖ ≤ C) :
    Tendsto (fun ε : ℝ => (∫ d, B (ε, d) * traceCauchyKernel N ε d) /
      Complex.Gamma ((N + 2 : ℝ) * ε : ℝ)) (𝓝[>] 0)
      (𝓝 ((N + 2 : ℂ) * (B (0, 0) * ∫ d, traceCauchyKernel N 1 d))) := by
  obtain ⟨C, hC⟩ := hb
  have hK := traceCauchyKernel_continuous N zero_lt_one
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hI : Tendsto (fun ε : ℝ => ∫ d, B (ε, ε • d) * traceCauchyKernel N 1 d)
      (𝓝[>] 0) (𝓝 (B (0, 0) * ∫ d, traceCauchyKernel N 1 d)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun d => C * ‖traceCauchyKernel N 1 d‖) ?_ ?_
      ((integrable_traceCauchyKernel N).norm.const_mul C) (.of_forall fun d => ?_)
    · refine hpos.mono fun ε hε => ?_
      have hc : Continuous (fun d : TodaState N => ε • d) := continuous_const_smul ε
      exact (((hm ε hε).comp hc).mul hK).aestronglyMeasurable
    · exact hC.mono fun ε h => .of_forall fun d => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h (ε • d)) (norm_nonneg _)
    · have he : Tendsto (fun ε : ℝ => (ε, ε • d)) (𝓝[>] 0) (𝓝 (0, 0)) := by
        have hc : Continuous (fun ε : ℝ => (ε, ε • d)) := by fun_prop
        simpa only [zero_smul] using hc.continuousAt.continuousWithinAt.tendsto
          (x := (0 : ℝ)) (s := Ioi 0)
      exact (hB.tendsto.comp he).mul_const _
  have hΓ : Tendsto (fun ε : ℝ => Complex.Gamma (((N + 2 : ℝ) * ε : ℝ) + 1))
      (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => (↑((N + 2 : ℝ) * ε) : ℂ) + 1) := by fun_prop
    have h := hc.continuousAt.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Ioi 0)
    simpa only [mul_zero, Complex.ofReal_zero, zero_add, Complex.Gamma_one, Function.comp_def] using
      Complex.continuousAt_Gamma_one.tendsto.comp (by
        simpa only [mul_zero, Complex.ofReal_zero, zero_add] using h)
  have hlim := (tendsto_const_nhds (x := (N + 2 : ℂ))).div hΓ one_ne_zero |>.mul hI
  rw [div_one] at hlim
  apply hlim.congr'
  filter_upwards [hpos] with ε hε
  exact (normalized_traceCauchy_integral_scale N hε (fun d => B (ε, d))).symm

private theorem traceCauchy_mass (N : ℕ) :
    (N + 2 : ℂ) * (∫ d, traceCauchyKernel N 1 d) = ((2 * Real.pi : ℝ) : ℂ) ^ (N + 1) := by
  obtain ⟨b, _, hc, hs, hrange, hb⟩ :=
    exists_contDiff_tsupport_subset (E := TodaState N) (x := 0) (n := ⊤) univ_mem
  let B : TodaState N → ℂ := fun d => b d
  have hB : ContDiff ℝ ∞ B := Complex.ofRealCLM.contDiff.comp hs
  have hBc : HasCompactSupport B :=
    hc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun _ h => by
      exact fun hz => h (by simp [B, hz]))
  have h0 : B 0 = 1 := by simp [B, hb]
  have hlim := traceCauchy_integral_tendsto N (fun q => B q.2)
    ((hB.continuous.comp continuous_snd).continuousAt) (fun _ _ => hB.continuous) (by
      refine ⟨1, .of_forall fun _ d => ?_⟩
      have hr := hrange (mem_range_self d)
      simpa [B, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2)
  have hcauchy := (cauchy_equal_trace_boundary (N + 1) B hBc hB).2
  rw [h0, one_mul] at hlim
  have hcauchy' : Tendsto (fun ε : ℝ => (∫ d, B d * traceCauchyKernel N ε d) /
      Complex.Gamma ((N + 2 : ℝ) * ε : ℝ)) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℝ) : ℂ) ^ (N + 1))) := by
    simpa only [h0, mul_one, traceCauchyKernel, traceFiber, sliceTraceChart_apply, zero_sub,
      traceCauchy, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hcauchy
  exact tendsto_nhds_unique hlim hcauchy'

/-- Extension of Astra (18) to bounded parameter families. Scaling gives an integrable
Cauchy majorant, and the fixed-amplitude cauchy_equal_trace_boundary fixes its mass. -/
theorem cauchy_equal_trace_boundary_family (N : ℕ) (B : ℝ × TodaState N → ℂ)
    (hB : ContinuousAt B (0, 0)) (hm : ∀ ε > 0, Continuous (fun d => B (ε, d)))
    (hb : ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ d, ‖B (ε, d)‖ ≤ C) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun d =>
      B (ε, d) * ∏ j : Fin (N + 2),
        ((ε : ℂ) + Complex.I * ↑(Fin.snoc (α := fun _ => ℝ) d (-trace d) j))⁻¹)) ∧
    Tendsto (fun ε : ℝ => (∫ d,
      B (ε, d) * ∏ j : Fin (N + 2),
        ((ε : ℂ) + Complex.I * ↑(Fin.snoc (α := fun _ => ℝ) d (-trace d) j))⁻¹) /
      Complex.Gamma ((N + 2 : ℝ) * ε : ℝ)) (𝓝[>] 0)
      (𝓝 (((2 * Real.pi : ℝ) : ℂ) ^ (N + 1) * B (0, 0))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, hC⟩ := hb
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε), hC] with ε hε hεB
    simpa only [traceCauchyKernel, traceFiber, sliceTraceChart_apply, zero_sub, traceCauchy] using
      (integrable_traceCauchy_mul N hε (hm ε hε) hεB).2
  · have h := traceCauchy_integral_tendsto N B hB hm hb
    rw [mul_left_comm, traceCauchy_mass, mul_comm (B (0, 0))] at h
    simpa only [traceCauchyKernel, traceFiber, sliceTraceChart_apply, zero_sub, traceCauchy] using h


end

end PathLaws.Whittaker
