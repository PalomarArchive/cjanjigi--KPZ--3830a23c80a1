module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.WalshIntegral

@[expose] public section

namespace GreensCDRP

open MeasureTheory

def IsMildSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (β : ℝ) (J₀ : ℝ → ℝ → Ω → ℝ)
    (U : ℝ → ℝ → Ω → ℝ) : Prop :=
  Measurable (fun q : Ω × Set.Ioi s × ℝ => U q.2.1 q.2.2 q.1) ∧
  (∀ (t : ℝ) (hst : s < t) (x : ℝ), Measurable[G t hst.le] (U t x)) ∧
  ∃ J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P, IsWalshIntegral P W s G J ∧
    ∀ (t : ℝ), s < t → ∀ x : ℝ, ∃ X : walshDomain P s G,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        (fun p => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 *
          heat (t - p.2.1) (x - p.2.2) * U p.2.1 p.2.2 p.1) ∧
      U t x =ᵐ[P] fun ω => J₀ t x ω + β * (J X : Ω → ℝ) ω

end GreensCDRP

end
