-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.BI.P1VectorFiltration.IsBrownianVectorOn
public import PathLaws.Frozen.BI.P11SimpleIntegral.ElementaryIntegralDomain
public import PathLaws.Frozen.BI.P11SimpleIntegral.TimeProbabilityMeasure
public import PathLaws.Frozen.BI.P12L2Integral.BrownianIntegralL2
public import KPZHorizon.Frozen.OCY.Mild.YSd
public import KPZHorizon.Frozen.OCY.Mild.SdRows
public import KPZHorizon.Frozen.OCY.Mild.YSdForward
public import KPZHorizon.Frozen.OCY.Mild.SdPoissonKernel
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StochasticForwardWindow.ForwardBrownianFiltration
public import PathLaws.Frozen.KH.StochasticForwardWindow.ForwardBrownianVector
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelInput
import KPZHorizon.Provider.OCY.Mild.YSdRestartedMild

@[expose] public section

open PathLaws.Polymer.SemiDiscrete
open MeasureTheory ProbabilityTheory PathLaws
open PathLaws.StochasticIntegral
open scoped NNReal

namespace KPZHorizon

theorem ySd_restarted_mild {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (x : ℝ) (T : ℝ≥0) :
    ∃ hForward : IsBrownianVectorOn
        (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1))
        1 T (fun u ω => forwardBrownianVector (sdRows B mn) x u.1 ω) P,
    ∀ ε : Set.Iic T,
    ∃ (F : Set.Iic T → Set.Icc mn.1.1 mn.1.2 →
        elementaryIntegralDomain
          (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1)) T P)
      (J : Set.Icc mn.1.1 mn.1.2 → Set.Iic T → Ω → ℝ),
      (∀ t : Set.Iic T, ε ≤ t → ∀ j : Set.Icc mn.1.1 mn.1.2,
        (∀ᵐ z ∂timeProbabilityMeasure T P,
          (F t j).1 z = deterministicKernelInput
            (sdPoissonKernel mn.1.2 j.1) (ySdForward B γ mn j x) ε t z.1 z.2) ∧
        J j t =ᵐ[P] (brownianIntegralL2 hForward j t (F t j) : Ω → ℝ)) ∧
      ∀ᵐ ω ∂P,
        (∀ j : Set.Icc mn.1.1 mn.1.2,
          ContinuousOn (fun t => J j t ω) (Set.Icc ε ⟨T, le_rfl⟩)) ∧
        ∀ t : Set.Iic T, ε ≤ t →
          ySd (fun r => B r ω) γ mn
            ⟨(x, x + (t.1 : ℝ)), le_add_of_nonneg_right t.1.2⟩ =
          (∑ j : Set.Icc mn.1.1 mn.1.2,
            sdPoissonKernel mn.1.2 j.1 (t.1 : ℝ) (ε.1 : ℝ) *
              ySdForward B γ mn j x ε.1 ω) +
          γ.1 * ∑ j : Set.Icc mn.1.1 mn.1.2, J j t ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.ySd_restarted_mild_provider P B hBmeas hB hindep γ mn x T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
