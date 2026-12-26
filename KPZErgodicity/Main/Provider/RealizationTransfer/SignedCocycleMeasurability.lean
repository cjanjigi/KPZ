module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma

@[expose] public section

/-! Use the signed-field σ-algebra of `thm:tot-erg` where the realization-transfer
statements require a measurable space on signed cocycles. -/
scoped[RealizationTransferSignedCocycle] attribute [instance] KPZErgodicity.signedCocycleSigma

end
