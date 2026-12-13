module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Main.Green.BusemannScalarStationaryLaw
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw
import HermiteSobolev.Space.Inclusion
import HermiteSobolev.Symmetry.L2Actions
import HermiteSobolev.Symmetry.TestActions
import HermiteSobolev.Gaussian.CanonicalLaw
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
import GreensCDRP.Setting.Provider.RnFieldRegular

/-! Stationary Brownian scalar paths and total ergodicity. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- `thm:unique.i`: the Brownian scalar law has a stationary path extension
that is ergodic under every nonzero time shift. -/
theorem brownian_scalar_stationary_totally_ergodic_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    MeasurableSet (brownianProfileDomain lam) ∧ Q (brownianProfileDomain lam) = 1 ∧
    IsProbabilityMeasure (brownianStateLaw Q lam) ∧
    AppendixCExtension.is_invariant_initial M (brownianStateLaw Q lam) ∧
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
    ∃ R : Measure (ℝ → AppendixCExtension.State), IsProbabilityMeasure R ∧
      Measure.map (fun p => p 0) R = brownianStateLaw Q lam ∧
      Measure.map (fun p : ℝ → AppendixCExtension.State =>
        fun t : Set.Ici (0 : ℝ) => p t) R =
          AppendixCExtension.forwardStateLaw M (brownianStateLaw Q lam) ∧
      Measure.map (fun p : ℝ → AppendixCExtension.State =>
        fun t : ℝ≥0 => continuousStateClass (p t)) R =
          quotientPathLaw M.probability (brownianClassLaw Q lam) S ∧
      (∀ u : ℝ, MeasurePreserving (AppendixCExtension.stateShift u) R R) ∧
      ∀ u : ℝ, u ≠ 0 → Ergodic (AppendixCExtension.stateShift u) R := by
  -- Construct the canonical auxiliary noise and its pointwise recall identity.
  obtain ⟨i, hi, _⟩ := HermiteSobolev.exists_unique_inclusion_provider
  let ι : HermiteSobolev.Inclusion := ⟨i, hi⟩
  obtain ⟨u, hu, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let U : HermiteSobolev.L2Actions := ⟨u, hu⟩
  obtain ⟨r, hr, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι U
  let T : HermiteSobolev.TestActions ι U := ⟨r, hr⟩
  obtain ⟨μ, hμ, _⟩ := HermiteSobolev.exists_unique_canonical_law_provider ι
  let P : HermiteSobolev.CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure P.1 := hμ.1
  obtain ⟨W, hW, hrecall⟩ := HermiteSobolev.exists_white_noise_extension_provider ι P
  have hW' := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W).1 hW
  -- The normalized regular Green field supplies the original-noise input.
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W hW'
  -- Construct the Busemann field from this very noise and Green field.
  obtain ⟨B, hB⟩ := exists_original_noise_busemann ι P W hW' hrecall Z hZ
  -- Apply the scalar law to the target model and arbitrary Brownian tilt.
  have hresult := busemann_scalar_stationary_law ι U T P W hW' hrecall Z hZ B hB Q hQ M lam
  rcases hresult with ⟨hdomain, hmass, hprob, hinv, S, hS, hSm, hRprob, hzero, hforward,
    hquot, hshift, herg⟩
  -- Its local path measure is definitionally the required singleton projection.
  let R : Measure (ℝ → AppendixCExtension.State) :=
    Measure.map (fun p : ℝ → Fin 1 → AppendixCExtension.State =>
      fun t : ℝ => p t 0) (busemannTuplePathLaw P.1 B (fun _ : Fin 1 => lam))
  refine ⟨hdomain, hmass, hprob, hinv, S, hS, hSm, ?_⟩
  refine ⟨R, hRprob, hzero, hforward, hquot, hshift, herg⟩

end KPZErgodicity

end
