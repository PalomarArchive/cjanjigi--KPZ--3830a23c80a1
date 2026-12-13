-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.IsD
public import PathLaws.Frozen.KH.Queues.IsR
public import PathLaws.Frozen.KH.Queues.IsDIterate
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Queues.Intertwining

@[expose] public section

namespace PathLaws.Queues

theorem d_intertwining (β : PositiveTemperature) (Y₂ Y₁ B₁ B₂ D₁ D₂ lhs rhs : PinnedPath)
    (hB₂ : is_r β B₁ Y₁ B₂) (hD₁ : is_d β B₁ Y₁ D₁)
    (hD₂ : is_d β B₂ Y₂ D₂) (hlhs : is_d β D₁ D₂ lhs)
    (hrhs : is_d_iterate β 2 (Fin.cons B₁ (Fin.cons Y₁ (fun _ : Fin 1 => Y₂))) rhs) :
    lhs = rhs :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.d_intertwining_provider β Y₂ Y₁ B₁ B₂ D₁ D₂ lhs rhs hB₂ hD₁ hD₂ hlhs hrhs
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
