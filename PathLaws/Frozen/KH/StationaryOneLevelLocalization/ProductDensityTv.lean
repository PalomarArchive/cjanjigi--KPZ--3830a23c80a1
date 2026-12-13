-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsProbabilityDensity
import PathLaws.Polymer.StationaryOneLevel.Localization

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

theorem product_density_tv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (p₀ p₁ : X → ℝ) (q₀ q₁ : Y → ℝ)
    (hp₀ : is_probability_density μ p₀) (hp₁ : is_probability_density μ p₁)
    (hq₀ : is_probability_density ν q₀) (hq₁ : is_probability_density ν q₁) :
    Integrable (fun x => |p₁ x - p₀ x|) μ ∧ Integrable (fun y => |q₁ y - q₀ y|) ν ∧
    Integrable (fun z : X × Y => |p₁ z.1 * q₁ z.2 - p₀ z.1 * q₀ z.2|) (μ.prod ν) ∧
    (∫ z : X × Y, |p₁ z.1 * q₁ z.2 - p₀ z.1 * q₀ z.2| ∂μ.prod ν) ≤
      (∫ x, |p₁ x - p₀ x| ∂μ) + ∫ y, |q₁ y - q₀ y| ∂ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOneLevel.product_density_tv_provider μ ν p₀ p₁ q₀ q₁ hp₀ hp₁ hq₀ hq₁
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOneLevel

end
-- FROZEN_ANCHOR_SUFFIX_END
