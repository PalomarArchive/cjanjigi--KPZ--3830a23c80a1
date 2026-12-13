module

public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofs
public import PathLaws.Measure.IncreasingBorelTests

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- `lm:mono`: increasing the terminal position increases the full path law,
including all bounded increasing Borel test expectations. -/
theorem icm_dirac_polymer_stoch_mono_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm)
      (x y : ℝ), x < y → ∀ M N : GreensCDRP.PathLaw r t,
      is_icm_dirac_polymer (Z ω) r t hrt f.1 x M →
      is_icm_dirac_polymer (Z ω) r t hrt f.1 y N →
      GreensCDRP.StochLE M.toMeasure N.toMeasure ∧
      ∀ F : GreensCDRP.Path r t → ℝ, Measurable F →
        (∃ C : ℝ, ∀ X, |F X| ≤ C) →
        (∀ X Y, (∀ u, X u ≤ Y u) → F X ≤ F Y) →
        Integrable F M.toMeasure ∧ Integrable F N.toMeasure ∧
        (∫ X, F X ∂M.toMeasure) ≤ ∫ X, F X ∂N.toMeasure := by
  -- Extend the companion continuous-test order to bounded increasing Borel tests.
  exact icm_dirac_polymer_stoch_mono_ae_of_borel_extension
    (fun Q R hcont =>
      PathLaws.integral_increasing_borel_path_test_le_of_continuous Q R hcont)
    P W hW Z hZ

end KPZErgodicity
