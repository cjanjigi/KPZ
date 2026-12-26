module

public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The pair trajectory `k` is obtained from the initial pair `p` at time zero
by the same physical evolution `H` in both coordinates, as for 𝐡 and 𝐡_Sh
in S, `lem:idempotence`, lines 1234–1238. -/
def isPhysicalPairFrom (H : PhysicalHeightEvolution) (p : ↥ckpz × ↥ckpz)
    (k : Set.Ici (0 : ℝ) → ↥ckpz × ↥ckpz) : Prop :=
  ∀ t : Set.Ici (0 : ℝ),
    let st := (⟨(0, t.1), t.2⟩ : {st : ℝ × ℝ // st.1 ≤ st.2})
    k t = (H (p.1, st), H (p.2, st))


end PathLaws.KS

end
