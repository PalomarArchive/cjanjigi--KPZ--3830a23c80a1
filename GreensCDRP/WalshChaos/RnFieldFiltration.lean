module

public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.WalshChaos.RnFieldMeasurable

/-!
# Run 057 item FM: measurability of an `R_n` field for the noise filtration

For a field `Z` satisfying `IsNormalizedGreenField` and `s < t`, the map `(ω, β, x, y) ↦ Z ω ((s, y, t, x), β)`
is measurable for the product of the noise filtration `noiseFiltration P W s t` and the Borel
σ-algebra.

Origin: Run 055 (R3, field assembly); intake audit F (Run 057), which repaired the imports.
-/

public section

namespace GreensCDRP

open MeasureTheory

theorem measurable_noiseFiltration_rnField {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) (s t : ℝ) (hst : s < t) :
    Measurable[MeasurableSpace.prod (noiseFiltration P W s t hst.le)
        (borel (ℝ × ℝ × ℝ))]
      fun q : Ω × ℝ × ℝ × ℝ => Z q.1 (⟨(s, q.2.2.2, t, q.2.2.1), hst.le⟩, q.2.1) := by
  exact (measurable_noiseSigma_rnField P W Z hZ s t hst).mono
    (sup_le_sup (MeasurableSpace.comap_mono (noiseSigma_le_noiseFiltration P W s t hst))
      le_rfl) le_rfl

end GreensCDRP

end
