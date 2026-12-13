module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
import GaussianAnalysis.MultipleIntegral.Uniqueness
import GreensCDRP.GaussianAdapters.Predicates
import GreensCDRP.GaussianAdapters.PlaneSplitting
import GreensCDRP.WalshChaos.ChaosSumConventions

/-!
# Run 080 intake: adp_R1

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GreensCDRP.GaussianAdapters.RnFieldPointwise`.

Origin: Run 077 (drafting), audited in Run 080 (group ADP-U)
-/

public section
namespace GreensCDRP.GaussianAdapters

open MeasureTheory
open scoped ENNReal

theorem isRnField_eval_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z₁ Z₂ : Ω → C(↥GreensCDRP.timeOrderedQuadruples × ℝ, ℝ))
    (hZ₁ : GreensCDRP.IsNormalizedGreenField P W Z₁) (hZ₂ : GreensCDRP.IsNormalizedGreenField P W Z₂) :
    ∀ p, (fun ω => Z₁ ω p) =ᵐ[P] fun ω => Z₂ ω p := by
  obtain ⟨_, I, hI, hZ₁⟩ := hZ₁
  obtain ⟨_, J, hJ, hZ₂⟩ := hZ₂
  have hIJ : I = J := by
    funext k
    exact GaussianAnalysis.isOffDiagonalMultipleWienerIntegral_unique volume
      volume_plane_splits P W k (I k) (J k)
      ((isMultipleWienerIntegral_iff P W k (I k)).mp (hI k))
      ((isMultipleWienerIntegral_iff P W k (J k)).mp (hJ k))
  subst J
  rintro ⟨⟨⟨s, y, t, x⟩, hst⟩, β⟩
  change s ≤ t at hst
  rcases lt_or_eq_of_le hst with hlt | heq
  · obtain ⟨V, hV, h₁⟩ := (hZ₁ s y t x β hst).1 hlt
    obtain ⟨V', hV', h₂⟩ := (hZ₂ s y t x β hst).1 hlt
    have hVV := GreensCDRP.hasChaosSeriesSum_unique P I β _ V V' hV hV'
    subst V'
    exact h₁.trans h₂.symm
  · filter_upwards [(hZ₁ s y t x β hst).2.1 heq,
      (hZ₂ s y t x β hst).2.1 heq] with ω h₁ h₂
    exact h₁.trans h₂.symm

end GreensCDRP.GaussianAdapters
end
