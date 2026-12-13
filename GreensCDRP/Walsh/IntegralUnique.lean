module

public import GreensCDRP.Frozen.Assumptions.WalshIntegral
import GreensCDRP.Walsh.Defs

/-!
# Uniqueness of the Walsh integral

The characterization in Walsh 1986, (2.6) and Theorem 2.5, determines the integral on
elementary integrands and hence on their closed span. This is the uniqueness input to
CDRP `lem:uniq`; it needs no white-noise or filtration-compatibility assumptions.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- Two Walsh integrals for the same noise and filtration agree on elementary integrands,
hence on the Walsh domain (Walsh 1986, Theorem 2.5; CDRP `lem:uniq`). -/
theorem walshIntegral_unique {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (J₁ J₂ : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P)
    (h₁ : IsWalshIntegral P W s G J₁) (h₂ : IsWalshIntegral P W s G J₂) : J₁ = J₂ := by
  have hle := span_walshElementarySet_le_walshDomain P s G
  -- The defining formula identifies both integrals on each elementary generator.
  have hcomp : J₁.toLinearMap ∘ₗ Submodule.inclusion hle =
      J₂.toLinearMap ∘ₗ Submodule.inclusion hle := by
    refine LinearMap.ext_on Submodule.span_span_coe_preimage ?_
    rintro e (he : (e : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) ∈
      walshElementaryIntegrands P s G 2)
    obtain ⟨a, b, has, B, Y, hab, hB, hBf, hYG, hY, hX⟩ := he
    have hR : MeasurableSet (Set.Ioc a b ×ˢ B) := measurableSet_Ioc.prod hB
    have hRf := volume_Ioc_prod_ne_top a b hBf
    show J₁ (Submodule.inclusion hle e) = J₂ (Submodule.inclusion hle e)
    exact Lp.ext ((h₁ _ a b has B Y hR hRf hab hYG hY hX).trans
      (h₂ _ a b has B Y hR hRf hab hYG hY hX).symm)
  -- Continuity extends equality from the dense elementary span.
  exact LinearIsometry.ext (congrFun ((denseRange_inclusion_walshDomain P s G).equalizer
    J₁.continuous J₂.continuous (funext fun c => LinearMap.congr_fun hcomp c)))

end GreensCDRP

end
