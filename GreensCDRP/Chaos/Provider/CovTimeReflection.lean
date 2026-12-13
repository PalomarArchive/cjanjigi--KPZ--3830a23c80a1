module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.S7TimeReflection
public import Mathlib.Probability.IdentDistrib
import GreensCDRP.Chaos.Law.Covariance
import GreensCDRP.Chaos.Transform.Pathwise

/-!
# Time reflection covariance of the chaos field

The chaos expansion transforms under time reflection as stated in `lem:cov`.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

universe u

/-- The chaos expansion transforms under time reflection as stated in `lem:cov`. Source:
`lem:cov:ref`. -/
theorem Provider.chaos_time_reflection_covariance :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
      (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
      (n : ℕ) (s y t x β : Fin n → ℝ) (V V' : Fin n → Lp ℝ 2 P),
      IsWhiteNoise P W →
      (∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k)) →
      (∀ j, s j < t j) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j) (y j) (t j) (x j) q /
          heat (t j - s j) (x j - y j)) (V j)) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (-t j) (x j) (-s j) (y j) q /
          heat ((-s j) - (-t j)) (y j - x j)) (V' j)) →
      (IdentDistrib (fun ω j => 1 + (V' j : Ω → ℝ) ω)
        (fun ω j => 1 + (V j : Ω → ℝ) ω) P P ∧
      IdentDistrib
        (fun ω j => heat ((-s j) - (-t j)) (y j - x j) *
          (1 + (V' j : Ω → ℝ) ω))
        (fun ω j => heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω)) P P) ∧
      (∀ θ : Ω → Ω, MeasurePreserving θ P P →
        (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
          (g : ℝ × ℝ → ℝ) =ᵐ[volume] timeReflectionFun (f : ℝ × ℝ → ℝ) →
          (fun ω => W f (θ ω)) =ᵐ[P] W g) →
        ∀ᵐ ω ∂P,
          (∀ j, 1 + (V' j : Ω → ℝ) (θ ω) = 1 + (V j : Ω → ℝ) ω) ∧
          (∀ j, heat ((-s j) - (-t j)) (y j - x j) *
          (1 + (V' j : Ω → ℝ) (θ ω)) =
            heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω))) := by
  intro Ω mΩ P W I n s y t x β V V' hW hI hst hV hV'
  exact ⟨normalized_chaos_timeReflection_joint_identDistrib P W I n s y t x β V V' hW hI hst hV hV',
    normalized_chaos_timeReflection_ae_eq_comp Ω P W I n s y t x β V V' hW hI hst hV hV'⟩

end GreensCDRP

end

