module

public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.WalshChaos.RnFieldMeasurable

/-!
# Run 057 item FM: measurability of an `R_n` field for the noise filtration

For a field `Z` satisfying `IsNormalizedGreenField` and `s < t`, the map `(ω, β, x, y) ↦ Z ω ((s, y, t, x), β)`
is measurable for the product of the noise filtration `noiseFiltration P W s t` and the Borel
σ-algebra.

Origin: Run 055 (R3, field assembly); intake audit F (Run 057), which repaired the imports.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology

-- Routine density step for lem:version(i). Choose a power-of-two denominator
-- large enough to fit a grid point strictly between the two endpoints.
private theorem dense_real_dyadics :
    Dense {r : ℝ | ∃ k : ℤ, ∃ m : ℕ, r = (k : ℝ) / 2 ^ m} := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (b - a)⁻¹ (one_lt_two : (1 : ℝ) < 2)
  have hgrid : (b - a)⁻¹ < ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    exact hm
  obtain ⟨k, hk⟩ := exists_div_btwn hab hgrid
  push_cast at hk
  exact ⟨(k : ℝ) / 2 ^ m, ⟨k, m, rfl⟩, hk⟩

-- lem:version(i), lines 1025 and 1034. Work inside each outer band separately.
private theorem measurable_noiseFiltration_rnField_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z)
    (s y t x β : ℝ) (hst : s ≤ t) :
    Measurable[noiseFiltration P W s t hst] fun ω => Z ω (⟨(s, y, t, x), hst⟩, β) := by
  -- The filtration is the intersection over all strict outer bands.
  intro A hA
  unfold noiseFiltration
  simp only [MeasurableSpace.measurableSet_iInf]
  intro a b has htb
  obtain ⟨l, hal, hls⟩ := EReal.exists_between_coe_real has
  obtain ⟨r, htr, hrb⟩ := EReal.exists_between_coe_real htb
  have hab := has.trans ((EReal.coe_le_coe_iff.2 hst).trans_lt htb)
  -- Approximate all five coordinates by dyadics, approaching the times from outside.
  obtain ⟨S, _, hS, hSlim⟩ :=
    dense_real_dyadics.exists_seq_strictMono_tendsto_of_lt (EReal.coe_lt_coe_iff.mp hls)
  obtain ⟨T, _, hT, hTlim⟩ :=
    dense_real_dyadics.exists_seq_strictAnti_tendsto_of_lt (EReal.coe_lt_coe_iff.mp htr)
  obtain ⟨Y, _, _, hYlim⟩ := dense_real_dyadics.exists_seq_strictMono_tendsto y
  obtain ⟨X, _, _, hXlim⟩ := dense_real_dyadics.exists_seq_strictMono_tendsto x
  obtain ⟨B, _, _, hBlim⟩ := dense_real_dyadics.exists_seq_strictMono_tendsto β
  have hST (n : ℕ) : S n < T n := (hS n).1.2.trans (hst.trans_lt (hT n).1.1)
  let p : ℕ → ↥timeOrderedQuadruples × ℝ :=
    fun n => (⟨(S n, Y n, T n, X n), (hST n).le⟩, B n)
  -- Each dyadic value is measurable in its own filtration, hence in this outer band.
  have hmeas (n : ℕ) : Measurable[noiseSigma P W a b hab] (fun ω => Z ω (p n)) := by
    have hdyad := (measurable_noiseSigma_rnField_apply P W Z hZ
      (S n) (Y n) (T n) (X n) (B n) (hST n)).mono
        (noiseSigma_le_noiseFiltration P W _ _ (hST n)) le_rfl
    exact hdyad.mono (noiseFiltration_le_noiseSigma P W _ _ (hST n).le a b
      (hal.trans (EReal.coe_lt_coe_iff.2 (hS n).1.1))
      ((EReal.coe_lt_coe_iff.2 (hT n).1.2).trans hrb)) le_rfl
  -- Pathwise continuity identifies the pointwise limit in this same sigma algebra.
  have hp : Tendsto p atTop (𝓝 (⟨(s, y, t, x), hst⟩, β)) :=
    (tendsto_subtype_rng.mpr
      (hSlim.prodMk_nhds (hYlim.prodMk_nhds (hTlim.prodMk_nhds hXlim)))).prodMk_nhds hBlim
  have hlim : Tendsto (fun n ω => Z ω (p n)) atTop
      (𝓝 (fun ω => Z ω (⟨(s, y, t, x), hst⟩, β))) :=
    tendsto_pi_nhds.mpr fun ω => ((Z ω).continuous.tendsto _).comp hp
  let : MeasurableSpace Ω := noiseSigma P W a b hab
  exact (measurable_of_tendsto_metrizable hmeas hlim) hA

/-- For fixed start and end times, the field is jointly measurable in the noise,
inverse temperature and spatial coordinates (thm:rnreg(v), line 236, via lem:version(i),
lines 1025 and 1034). -/
theorem measurable_noiseFiltration_rnField {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) (s t : ℝ) (hst : s < t) :
    Measurable[MeasurableSpace.prod (noiseFiltration P W s t hst.le)
        (borel (ℝ × ℝ × ℝ))]
      fun q : Ω × ℝ × ℝ × ℝ => Z q.1 (⟨(s, q.2.2.2, t, q.2.2.1), hst.le⟩, q.2.1) := by
  -- Combine fixed-parameter filtration measurability with continuity in (β, x, y).
  have hc : ∀ ω : Ω, Continuous fun b : ℝ × ℝ × ℝ =>
      Z ω (⟨(s, b.2.2, t, b.2.1), hst.le⟩, b.1) := by
    intro ω
    refine (Z ω).continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_fst)
    fun_prop
  have hu : Measurable[(inferInstance : MeasurableSpace (ℝ × ℝ × ℝ)).prod
      (noiseFiltration P W s t hst.le)]
      (Function.uncurry fun (b : ℝ × ℝ × ℝ) (ω : Ω) =>
        Z ω (⟨(s, b.2.2, t, b.2.1), hst.le⟩, b.1)) :=
    measurable_uncurry_of_continuous_of_measurable hc
      (fun b => measurable_noiseFiltration_rnField_apply P W Z hZ s b.2.2 t b.2.1 b.1 hst.le)
  rw [← (BorelSpace.measurable_eq : (inferInstance : MeasurableSpace (ℝ × ℝ × ℝ)) = _)]
  exact hu.comp measurable_swap

end GreensCDRP

end
