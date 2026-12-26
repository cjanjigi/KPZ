module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace KPZHorizon

open KPZErgodicity

/-- The rescaled signed family on the right of H `Zbeq`. The slope is
`lambda / beta^2`, and the one-sided sign is unchanged (KH-E31). -/
noncomputable def sheScaledBusemann (β : PathLaws.Queues.PositiveTemperature)
    (b : SignedCocycle) : SignedCocycle :=
  fun lam sig =>
    ⟨fun q => b (lam / β.1 ^ 2) sig
      ((β.1 ^ 4 * q.1.1, β.1 ^ 2 * q.1.2), (β.1 ^ 4 * q.2.1, β.1 ^ 2 * q.2.2)),
      (b (lam / β.1 ^ 2) sig).continuous.comp (by fun_prop)⟩

end KPZHorizon

end
