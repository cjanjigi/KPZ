module

public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineSign

@[expose] public section

namespace PathLaws.KS

scoped notation "σ₊" => (Subtype.mk (1 : ℝ) (Or.inl rfl) : HalfLineSign)
scoped notation "σ₋" => (Subtype.mk (-1 : ℝ) (Or.inr rfl) : HalfLineSign)

end PathLaws.KS

end
