module

public import PathLaws.Provider.KS.Spaces.Instances
public import PathLaws.Frozen.KS.Spaces.X
public import GreensCDRP.Topology.CKPZ.ExpLog
public import GreensCDRP.Topology.CICM.Coordinates

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

 /-- The topology in Dunlap–Sørensen, lines 802–806, gives continuous height evaluation.
This Lean derivation uses compact-open density evaluation and the log homeomorphism. -/
theorem continuous_height_eval (x : ℝ) :
    Continuous (fun f : ↥GreensCDRP.ckpz => f.1 x) := by
  let : TopologicalSpace ↥GreensCDRP.cicm := GreensCDRP.cicmTopology
  have hv : Continuous (fun f : ↥GreensCDRP.cicm => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val
  have he : Continuous (fun f : ↥GreensCDRP.ckpz => (GreensCDRP.expCKPZ f).1 x) :=
    (continuous_eval_const x).comp (hv.comp GreensCDRP.continuous_expCKPZ)
  have hl := he.log (fun f => (Real.exp_pos (f.1 x)).ne')
  simpa only [GreensCDRP.expCKPZ_apply, Real.log_exp] using hl

namespace OpenMathHelpers

private lemma x_borel_monotone_of_continuous_of_rat_lt {f : ℝ → ℝ}
    (hf : Continuous f)
    (h : ∀ q r : ℚ, q < r → f (q : ℝ) < f (r : ℝ)) :
    Monotone f := by
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · exact le_rfl
  by_contra hn
  have hyx : f y < f x := lt_of_not_ge hn
  let ε : ℝ := (f x - f y) / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith
  have hfx : ContinuousAt f x := hf.continuousAt
  have hfy : ContinuousAt f y := hf.continuousAt
  obtain ⟨δx, hδx, hcontx⟩ := Metric.continuousAt_iff.mp hfx ε hε
  obtain ⟨δy, hδy, hconty⟩ := Metric.continuousAt_iff.mp hfy ε hε
  obtain ⟨q, hq₁, hq₂⟩ :=
    exists_rat_btwn (show x - δx < x by linarith)
  obtain ⟨r, hr₁, hr₂⟩ :=
    exists_rat_btwn (show y < y + δy by linarith)
  have hqdist : dist (q : ℝ) x < δx := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq₂)]
    linarith
  have hrdist : dist (r : ℝ) y < δy := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr₁)]
    linarith
  have hqx := hcontx hqdist
  have hry := hconty hrdist
  rw [Real.dist_eq] at hqx hry
  have hqlow : f x - ε < f (q : ℝ) := by
    have hq' := (abs_lt.mp hqx).1
    linarith
  have hrhigh : f (r : ℝ) < f y + ε := by
    have hr' := (abs_lt.mp hry).2
    linarith
  have hqr_real : (q : ℝ) < (r : ℝ) := by
    linarith
  have hqr : q < r := by
    exact_mod_cast hqr_real
  have hstrict := h q r hqr
  dsimp only [ε] at hqlow hrhigh
  linarith

private lemma x_borel_strictMono_of_continuous_of_rat_lt {f : ℝ → ℝ}
    (hf : Continuous f)
    (h : ∀ q r : ℚ, q < r → f (q : ℝ) < f (r : ℝ)) :
    StrictMono f := by
  have hmono : Monotone f :=
    PathLaws.KS.OpenMathHelpers.x_borel_monotone_of_continuous_of_rat_lt hf h
  intro x y hxy
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
  obtain ⟨r, hqr, hry⟩ := exists_rat_btwn hqy
  have hqr' : q < r := by
    exact_mod_cast hqr
  calc
    f x ≤ f (q : ℝ) := hmono hxq.le
    _ < f (r : ℝ) := h q r hqr'
    _ ≤ f y := hmono hry.le

/-- For `eq:Xthetadef`, rational comparisons characterize strict monotonicity for continuous profiles. -/
theorem x_borel_measurableSet_strictMono {α : Type*} [MeasurableSpace α]
    (f : α → ℝ → ℝ)
    (hf : ∀ a, Continuous (f a))
    (hm : ∀ q : ℚ, Measurable (fun a => f a (q : ℝ))) :
    MeasurableSet {a | StrictMono (f a)} := by
  classical
  have hset :
      {a | StrictMono (f a)} =
        ⋂ q : ℚ, ⋂ r : ℚ, ⋂ (_ : q < r),
          {a | f a (q : ℝ) < f a (r : ℝ)} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro ha q r hqr
      exact ha (show (q : ℝ) < (r : ℝ) by exact_mod_cast hqr)
    · intro ha
      refine
        PathLaws.KS.OpenMathHelpers.x_borel_strictMono_of_continuous_of_rat_lt
          (hf a) ?_
      intro q r hqr
      exact ha q r hqr
  rw [hset]
  exact MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ =>
        measurableSet_lt (hm q) (hm r)

end OpenMathHelpers

end PathLaws.KS

end
