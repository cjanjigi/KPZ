module

public import PathLaws.Polymer.OCY.TodaDoobTopBridge
public import PathLaws.BrownianBridgeGibbs.Exterior
public import PathLaws.BrownianBridgeGibbs.Update
public import Mathlib.CategoryTheory.Countable

/-! The interior top-coordinate bridge in Corwin–Hammond, `RNFKeqnSpec`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY
/-- Corwin–Hammond `RNFKeqnSpec`: continuous paths on the bridge window. -/
abbrev Window (a b : ℝ≥0) := C(Icc (a : ℝ) (b : ℝ), ℝ)
/-- Corwin–Hammond `RNFKeqnSpec`: the observation times outside the window. -/
abbrev ExteriorDomain (t a b : ℝ≥0) := ↥((Iic a ∪ Ici b) ∩ Iic t)
/-- Corwin–Hammond `RNFKeqnSpec`: indices of bonds adjacent to the top row. -/
abbrev Bonds (N : ℕ) := {i : Fin N // i.1 = 0}
/-- Corwin–Hammond `RNFKeqnSpec`: the exterior top path and lower rows. -/
abbrev Observation (N : ℕ) (t a b : ℝ≥0) :=
  C(ExteriorDomain t a b, ℝ) × (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ))
/-- Corwin–Hammond `RNFKeqnSpec`: the bridge endpoints and adjacent lower paths. -/
abbrev BridgeData (N : ℕ) (a b : ℝ≥0) := (ℝ × ℝ) × (Bonds N → Window a b)
/-- Corwin–Hammond `RNFKeqnSpec`: the exterior observation domain is locally compact. -/
instance bridgeExteriorLocallyCompact (t a b : ℝ≥0) :
    LocallyCompactSpace (ExteriorDomain t a b) :=
  ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace
/-- Corwin–Hammond `RNFKeqnSpec`: the exterior and lower-row observation. -/
def observe {N : ℕ} (t a b : ℝ≥0) (x : TodaState N)
    (w : InputPaths N) : Observation N t a b :=
  (⟨fun v => x 0 + w 0 v.1, by fun_prop⟩,
    fun i => brownianSegment t (x i.succ) (w i.succ))
/-- Corwin–Hammond `RNFKeqnSpec`: the top path restricted to the window. -/
def segment {N : ℕ} (a b : ℝ≥0) (x : TodaState N)
    (w : InputPaths N) : Window a b :=
  ⟨fun u => x 0 + w 0 ⟨u.1, a.coe_nonneg.trans u.2.1⟩, by fun_prop⟩
/-- Corwin–Hammond `RNFKeqnSpec`: the bridge data extracted from an observation. -/
def minimal {N : ℕ} {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t)
    (o : Observation N t a b) : BridgeData N a b :=
  ((o.1 ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩, o.1 ⟨b, Or.inr le_rfl, hbt⟩),
    fun i => ⟨fun u => o.2 i.1 ⟨u.1, a.coe_nonneg.trans u.2.1,
      u.2.2.trans (show (b : ℝ) ≤ t from hbt)⟩, by fun_prop⟩)
/-- Corwin–Hammond `RNFKeqnSpec`: the observation is continuous in the input paths. -/
theorem continuous_observe {N : ℕ} (t a b : ℝ≥0) (x : TodaState N) :
    Continuous (observe t a b x) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : InputPaths N × ExteriorDomain t a b => x 0 + p.1 0 p.2.1)
    fun_prop
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : InputPaths N × Icc (0 : ℝ) (t : ℝ) =>
      x i.succ + p.1 i.succ ⟨p.2.1, p.2.2.1⟩)
    fun_prop
/-- Corwin–Hammond `RNFKeqnSpec`: the window segment is continuous in the input paths. -/
theorem continuous_segment {N : ℕ} (a b : ℝ≥0) (x : TodaState N) :
    Continuous (segment a b x) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : InputPaths N × Icc (a : ℝ) (b : ℝ) =>
    x 0 + p.1 0 ⟨p.2.1, a.coe_nonneg.trans p.2.2.1⟩)
  fun_prop
/-- Corwin–Hammond `RNFKeqnSpec`: the bridge data depend continuously on the observation. -/
theorem continuous_minimal {N : ℕ} {t a b : ℝ≥0}
    (hab : a < b) (hbt : b ≤ t) : Continuous (@minimal N t a b hab hbt) := by
  apply Continuous.prodMk
  · exact ((continuous_eval_const _).comp continuous_fst).prodMk
      ((continuous_eval_const _).comp continuous_fst)
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Observation N t a b × Icc (a : ℝ) (b : ℝ) =>
      p.1.2 i.1 ⟨p.2.1, a.coe_nonneg.trans p.2.2.1,
        p.2.2.2.trans (show (b : ℝ) ≤ t from hbt)⟩)
    fun_prop
/-- Corwin–Hammond `RNFKeqnSpec`: the interaction between the top path and its adjacent bonds. -/
noncomputable def topBond {N : ℕ} {a b : ℝ≥0}
    (d : BridgeData N a b) (z : Window a b) (u : Icc (a : ℝ) (b : ℝ)) : ℝ :=
  ∑ i : Bonds N, Real.exp (d.2 i u - z u)
/-- Corwin–Hammond `RNFKeqnSpec`: the exponential weight of the top interaction. -/
noncomputable def topWeight {N : ℕ} {a b : ℝ≥0}
    (d : BridgeData N a b) (z : Window a b) : ℝ :=
  Real.exp (-(∫ u, topBond d z u ∂volume.comap Subtype.val))
-- Coarsening an observation preserves a kernel that already factors through it.
/-- Corwin–Hammond `RNFKeqnSpec`: coarsening an observation preserves a kernel that factors through it. -/
theorem coarsen_joint {A D E : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace E]
    (μ : Measure A) [SFinite μ] (κ : Kernel A E) [IsMarkovKernel κ]
    (B : Kernel D E) [IsMarkovKernel B] (r : A → D) (hr : Measurable r)
    (hκ : ∀ a, κ a = B (r a)) :
    (μ ⊗ₘ κ).map (fun p => (r p.1, p.2)) = (μ.map r) ⊗ₘ B := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), Measure.lintegral_compProd (by fun_prop),
    Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right' (κ := B)) hr]
  exact lintegral_congr fun a => by rw [hκ a]
-- An independent lower observation can be adjoined before the coarsening.
/-- Corwin–Hammond `RNFKeqnSpec`: an independent observation can be adjoined before coarsening. -/
theorem adjoin_joint {A D E L : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace L]
    (μ : Measure A) (ν : Measure L) [SFinite μ] [SFinite ν]
    (κ : Kernel A E) [IsMarkovKernel κ] (B : Kernel (D × L) E) [IsMarkovKernel B]
    (r : A → D) (hr : Measurable r) (hκ : ∀ a l, κ a = B (r a, l)) :
    ((μ ⊗ₘ κ).prod ν).map (fun p => ((r p.1.1, p.2), p.1.2)) =
      ((μ.map r).prod ν) ⊗ₘ B := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun p : (A × E) × L => f ((r p.1.1, p.2), p.1.2)) := by
    fun_prop
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ hm.aemeasurable,
    Measure.lintegral_compProd hm.lintegral_prod_right,
    Measure.lintegral_compProd hf,
    lintegral_prod _ (hf.lintegral_kernel_prod_right' (κ := B)).aemeasurable]
  rw [lintegral_map (by fun_prop) hr]
  apply lintegral_congr
  intro e
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro l
    rw [hκ e l]
  · exact (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
end PathLaws.Polymer.OCY
