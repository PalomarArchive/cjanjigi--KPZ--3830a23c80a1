module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The off-diagonal rule for multiple Wiener–Itô integrals
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory
open scoped ENNReal

/-- `I` obeys the off-diagonal rule of the multiple Wiener–Itô integral of order `k` with
respect to `W`: `I` is a continuous linear map `L²(μ^k) → L²(P)` with
`I(1_{A_1 × ⋯ × A_k}) = W(1_{A_1}) ⋯ W(1_{A_k})` almost surely for pairwise disjoint measurable
sets `A_1, …, A_k` of finite measure (Nualart 2006, §1.1.2: the elementary functions that vanish
on the diagonals). When `μ` is σ-finite and atomless (every measurable set of positive measure
contains a measurable subset of strictly smaller positive measure), these indicators span a dense
subspace of `L²(μ^k)`, so at most one `I` obeys the rule, and for a white noise `W` the standard
integral `I_k` does; results about `I_k` carry these two hypotheses. When `μ` has an atom and
`k ≥ 2`, the rule does not determine `I`. Order zero sends constants to constants (the product
over no sets is `1`). No isometry is asserted on nonsymmetric kernels. -/
def IsOffDiagonalMultipleWienerIntegral {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i))
    (hAf : ∀ i, μ (A i) ≠ ∞)
    (hAp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A) ≠ ∞),
    Pairwise (Function.onFun Disjoint A) →
    (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) : Ω → ℝ) =ᵐ[P]
      fun ω => ∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω

end GaussianAnalysis

end
