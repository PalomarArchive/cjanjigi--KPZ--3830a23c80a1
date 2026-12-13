module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.DyadicPoints
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.WalshChaos.NoiseMeasurableField
import GreensCDRP.WalshChaos.RnFieldCommonEvent
import GreensCDRP.WalshChaos.RnFieldFiltration
import GreensCDRP.Chaos.Positivity.Positive

/-!
# Ordinary assembly of the regular normalized field

Run 091 field_RF: the exact conclusion of the frozen root, under a distinct ordinary name.
Downstream helpers may import this ordinary module; they must not import the draft provider.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

/-- The source-facing regular field conclusion, assembled without a provider import. -/
theorem exists_regular_rnField :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∃ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ),
      IsNormalizedGreenField P W Z ∧
      Measurable[⨆ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        MeasurableSpace.comap (W f) inferInstance] Z ∧
      (∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
        ∃ V U : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P,
          (∀ s y t x β : ℝ, ![s, y, t, x, β] ∈ dyadicPoints 5 → s < t →
            HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y))
              (V s y t x β) ∧
            HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q) (U s y t x β)) ∧
          ∀ᵐ ω ∂P,
            (∀ (s y t x β : ℝ) (h : s < t), ![s, y, t, x, β] ∈ dyadicPoints 5 →
              1 + V s y t x β ω = Z ω (⟨(s, y, t, x), h.le⟩, β) ∧
              heat (t - s) (y - x) + U s y t x β ω =
                heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) ∧
            (∀ t x y β : ℝ, Z ω (⟨(t, y, t, x), le_refl t⟩, β) = 1) ∧
            (∀ (s y t x : ℝ) (h : s ≤ t), Z ω (⟨(s, y, t, x), h⟩, 0) = 1) ∧
            (∀ (s y t x β : ℝ) (h : s ≤ t), 0 < Z ω (⟨(s, y, t, x), h⟩, β))) ∧
      ∀ (s t : ℝ) (h : s < t),
        Measurable[MeasurableSpace.prod (noiseFiltration P W s t h.le) (borel (ℝ × ℝ × ℝ))]
          fun q : Ω × ℝ × ℝ × ℝ => Z q.1 (⟨(s, q.2.2.2, t, q.2.2.1), h.le⟩, q.2.1) := by
  intro Ω _ P _ W hW
  obtain ⟨Z, hZ, hZm⟩ := exists_isRnField_noise_measurable P W hW
  obtain ⟨I, hI, V, U, hVU, hev⟩ := isRnField_exists_dyadic_sums_common_event P W Z hZ
  refine ⟨Z, hZ, hZm, ⟨I, hI, V, U, hVU, ?_⟩,
    fun s t h => measurable_noiseFiltration_rnField P W Z hZ s t h⟩
  filter_upwards [hev, isRnField_ae_positive Ω P W hW Z hZ] with ω h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

end GreensCDRP

end
