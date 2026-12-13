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
import GreensCDRP.WalshChaos.RegularField

/-!
# Regular normalized Green field

A continuous normalized chaos field with simultaneous positivity, diagonal values and filtration
measurability (`thm:rnreg`).
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

/-- A regular normalized chaos field with simultaneous path properties (`thm:rnreg`). -/
theorem exists_regular_normalizedGreenField :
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
  exact GreensCDRP.exists_regular_rnField

end GreensCDRP.Provider

end
