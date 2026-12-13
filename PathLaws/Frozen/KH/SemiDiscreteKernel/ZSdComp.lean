-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PathLaws.Polymer.SemiDiscrete.Boundary

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

theorem zSd_comp (B : Environment) (β : InverseTemperature) (m r n : ℤ)
    (hmr : m < r) (hrn : r ≤ n) (x y : ℝ) (hxy : x < y) :
    Integrable (fun w : Set.Icc x y =>
      (zSd B β ⟨(r, n), hrn⟩ ⟨(w.1, y), w.2.2⟩).1 *
        (zSd B β ⟨(m, r - 1), by omega⟩ ⟨(x, w.1), w.2.1⟩).1)
      (volume.comap (Subtype.val : Set.Icc x y → ℝ)) ∧
    (zSd B β ⟨(m, n), hmr.le.trans hrn⟩ ⟨(x, y), hxy.le⟩).1 =
      ∫ w : Set.Icc x y,
        (zSd B β ⟨(r, n), hrn⟩ ⟨(w.1, y), w.2.2⟩).1 *
          (zSd B β ⟨(m, r - 1), by omega⟩ ⟨(x, w.1), w.2.1⟩).1
        ∂(volume.comap (Subtype.val : Set.Icc x y → ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.zSd_comp_provider B β m r n hmr hrn x y hxy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
