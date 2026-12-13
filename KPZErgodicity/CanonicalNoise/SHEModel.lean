module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel

/-!
# A SHE model with a prescribed Green field

The factory retains the supplied probability space, white noise, normalized Green
field and temporal action from the standing assumptions `sec:prob-space`, `S7`
and `S9`. In particular, it makes no further choice of a Green field.
-/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

local notation "PlaneL2" => Lp ℝ 2 (volume : Measure (ℝ × ℝ))

/-- Package the supplied Green field and temporal action into the SHE model of
`sec:prob-space`, `S7`, `S9`, `women` and `thm:She1`, preserving all supplied data. -/
theorem exists_sheModel_with_green
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [PolishSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hcomplete : P.IsComplete)
    (hborel : borel Ω ≤ ‹MeasurableSpace Ω›)
    (W : PlaneL2 → Ω → ℝ) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (θ : ℝ → Ω ≃ᵐ Ω)
    (hzero : ∀ ω, θ 0 ω = ω)
    (hadd : ∀ u v ω, θ (u + v) ω = θ u (θ v ω))
    (hcont : ∀ u, Continuous (θ u))
    (hpres : ∀ u, MeasurePreserving (θ u) P P)
    (hcov : ∀ (u : ℝ) (f g : PlaneL2),
      (g : ℝ × ℝ → ℝ) =ᵐ[volume]
        GreensCDRP.shiftFun (-u) 0 f →
      (fun ω => W f (θ u ω)) =ᵐ[P] W g) :
    ∃ M : KPZErgodicity.AppendixCExtension.SHEModel Ω,
      M.topology = (inferInstance : TopologicalSpace Ω) ∧
      M.probability = P ∧ M.noise = W ∧ M.green = Z ∧
      ∀ u ω, M.noiseShift u ω = θ u ω := by
  -- Retain the supplied space, field and action in each structure component.
  let M : AppendixCExtension.SHEModel Ω :=
    { topology := inferInstance
      polish := inferInstance
      borel_le := hborel
      probability := P
      isProbability := inferInstance
      complete := hcomplete
      noise := W
      whiteNoise := hW
      green := Z
      rnField := hZ
      noiseShift := θ
      shift_zero := hzero
      shift_add := hadd
      shiftContinuous := hcont
      shiftPreserving := hpres
      noise_covariance := hcov }
  -- All requested identifications hold by projection of this construction.
  exact ⟨M, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

end KPZErgodicity

end
