-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevel.G
import PathLaws.Polymer.StationaryOneLevel.Localization

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem expected_derivative_of_domination {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f Df : ℝ → Ω → ℝ) (T G : Ω → ℝ) (l r a : ℝ) (ha : a ∈ Ioo l r)
    (hf : ∀ x ∈ Ioo l r, Integrable (fun s => T s * f x s) P)
    (hm : ∀ x ∈ Ioo l r, AEMeasurable (fun s => T s * Df x s) P)
    (hd : ∀ᵐ s ∂P, ∀ x ∈ Ioo l r, HasDerivAt (fun u => f u s) (Df x s) x)
    (hG : Integrable G P) (hb : ∀ᵐ s ∂P, ∀ x ∈ Ioo l r, |T s * Df x s| ≤ G s) :
    Integrable (fun s => T s * Df a s) P ∧
    HasDerivAt (fun x => ∫ s, T s * f x s ∂P) (∫ s, T s * Df a s ∂P) a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.expected_derivative_of_domination_provider P f Df T G l r a ha hf hm hd hG hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
