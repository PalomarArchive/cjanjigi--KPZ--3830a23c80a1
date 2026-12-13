module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.MildSolutions.BG.HasExponentiallyBoundedInitialMoments
public import GreensCDRP.Frozen.MildSolutions.BG.InitialDensityMeasure
public import GreensCDRP.Frozen.MildSolutions.BG.IsSuperpositionProcess
public import GreensCDRP.Frozen.MildSolutions.BG.HasContinuousPathOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsModificationOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsIndistinguishableOn
public import GreensCDRP.Frozen.MildSolutions.BG.InitialHeatIntegrable
public import GreensCDRP.Frozen.MildSolutions.BG.SuperpositionFinite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.MildSolutions.Provider.SuperpositionMildBG
import GreensCDRP.MildSolutions.SuperpositionBGEndpoint
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# BG superposition with its initial endpoint

The closed-time conclusion of `lem:uniq` under `eq:BGcond`, using the
initial-density limit in `prop:IC:fcont` and the sealed strict-time provider.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

/-- In `lem:uniq` under `eq:BGcond`, the prescribed superposition is mild and
continuous through its initial time. Continuous mild solutions agree with it
on the closed domain of `thm:appexist:BG`, including the initial endpoint. -/
theorem Provider.superposition_isMildSolution_and_ae_continuousOn_Ici_of_exponentially_bounded_initial_moments :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (s β : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω), IsNoiseCompatible P W s G →
    ∀ X₀ : Ω → C(ℝ, ℝ), Measurable[G s le_rfl] X₀ →
      (∀ᵐ ω ∂P, ∀ z : ℝ, 0 ≤ X₀ ω z) →
      (∀ᵐ ω ∂P, initialDensityMeasure (X₀ ω) ∈ icm) →
      HasExponentiallyBoundedInitialMoments P X₀ →
      (∀ᵐ ω ∂P, InitialHeatIntegrable s (X₀ ω)) ∧
      (∀ᵐ ω ∂P, SuperpositionFinite (Z ω) β s (X₀ ω)) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        IsSuperpositionProcess Z β s X₀ V →
        (∀ (x : ℝ) (ω : Ω), V s x ω = X₀ ω x) →
        IsMildSolution P W s G β (fun t x ω => ∫ z, heat (t - s) (x - z) * X₀ ω z) V ∧
        (∀ᵐ ω ∂P,
          InitialHeatIntegrable s (X₀ ω) ∧
          SuperpositionFinite (Z ω) β s (X₀ ω) ∧
          HasContinuousPathOn (Set.Ici s) V ω) ∧
        ∀ U : ℝ → ℝ → Ω → ℝ,
          IsMildSolution P W s G β (fun t x ω => ∫ z, heat (t - s) (x - z) * X₀ ω z) U →
          IsModificationOn P (Set.Ioi s) U V ∧
          ((∀ᵐ ω ∂P, HasContinuousPathOn (Set.Ioi s) U ω) →
            IsIndistinguishableOn P (Set.Ioi s) U V) ∧
          ((∀ᵐ ω ∂P, HasContinuousPathOn (Set.Ici s) U ω) →
            IsIndistinguishableOn P (Set.Ici s) U V) :=
  by
  intro Ω _ P _ W hW Z hZ s β G hG X₀ hX₀ hnonneg hicm hBG
  -- Apply the sealed strict-time result to the same datum and process.
  obtain ⟨hheat, hfinite, hv1⟩ :=
    Provider.superposition_isMildSolution_and_ae_continuousOn_Ioi_of_exponentially_bounded_initial_moments Ω P W hW Z hZ s β G hG
      X₀ hX₀ hnonneg hicm hBG
  refine ⟨hheat, hfinite, ?_⟩
  intro V hV hVs
  obtain ⟨hmild, hVstrict, huniq⟩ := hv1 V hV
  -- The common density-limit event extends the prescribed V to its initial datum.
  have hVclosed : ∀ᵐ ω ∂P, HasContinuousPathOn (Set.Ici s) V ω := by
    filter_upwards [continuousOn_closed_of_superposition_density_limit_ae
      Ω P W hW Z hZ, hnonneg, hicm, hVstrict] with ω hlimit hpos hμ hcont
    exact hlimit s β (X₀ ω) hpos hμ (fun t x => V t x ω)
      (fun t h x => hV t h x ω) (fun x => hVs x ω) hcont
  refine ⟨hmild, ?_, ?_⟩
  · -- Keep integrability, finiteness and closed continuity on one event.
    filter_upwards [hheat, hfinite, hVclosed] with ω hheatω hfiniteω hcontω
    exact ⟨hheatω, hfiniteω, hcontω⟩
  intro U hU
  obtain ⟨hmod, hind⟩ := huniq U hU
  refine ⟨hmod, hind, ?_⟩
  intro hUclosed
  -- Restrict closed continuity to invoke strict-time indistinguishability.
  have hUstrict : ∀ᵐ ω ∂P, HasContinuousPathOn (Set.Ioi s) U ω := by
    filter_upwards [hUclosed] with ω hcont
    exact hcont.mono (fun p hp => ⟨hp.1.le, hp.2⟩)
  have heq := hind hUstrict
  -- Extend equality to t = s by continuity on the closure of the strict domain.
  filter_upwards [heq, hUclosed, hVclosed] with ω heqω hUω hVω
  intro t ht x
  have hUV : Set.EqOn (fun p : ℝ × ℝ => U p.1 p.2 ω)
      (fun p : ℝ × ℝ => V p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ) :=
    fun p hp => heqω p.1 hp.1 p.2
  have hsubset : Set.Ioi s ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ici s ×ˢ Set.univ :=
    fun p hp => ⟨hp.1.le, hp.2⟩
  have hclosure : Set.Ici s ×ˢ (Set.univ : Set ℝ) ⊆
      closure (Set.Ioi s ×ˢ Set.univ) := by
    rw [closure_prod_eq, closure_Ioi, closure_univ]
  exact hUV.of_subset_closure hUω hVω hsubset hclosure
    (show (t, x) ∈ Set.Ici s ×ˢ Set.univ from ⟨ht, Set.mem_univ x⟩)

end GreensCDRP

end
