module

public import GreensCDRP.Frozen.Assumptions.WalshDomain
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

def IsWalshIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (X : walshDomain P s G) (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ)
    (hR : MeasurableSet (Set.Ioc a b ×ˢ B))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞),
    a < b → Measurable[G a has] Y → MemLp Y 2 P →
    ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      (fun p => Y p.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p.2) →
    (J X : Ω → ℝ) =ᵐ[P] fun ω => Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω

end GreensCDRP

end
