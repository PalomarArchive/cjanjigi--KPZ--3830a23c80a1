module

public import HermiteSobolev.Gaussian.WeightedCoordinates
public import HermiteSobolev.Space.HilbertDual
public import HermiteSobolev.Gaussian.Moments
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# A measurable dual Gaussian series

Square-summable weighted coordinates synthesize a norm-convergent orthogonal
Hilbert series. Riesz representation and masked finite sums give its measurable
version, as needed in `sec:WNsetting` and `prop:mixing`.
-/

@[expose] public section

namespace HermiteSobolev

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- The weighted Gaussian orthogonal series has a measurable strong-dual version
with simultaneous basis evaluations (`sec:WNsetting`, `prop:mixing`). -/
theorem exists_measurable_dual_gaussian_series
    {I E : Type*} [Countable I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : HilbertBasis I ℝ E)
    (w : I → ℝ) (hw : Summable (fun i => w i ^ 2)) :
    let γ := Measure.infinitePi (fun _ : I => gaussianReal 0 1)
    ∃ Φ : (I → ℝ) → StrongDual ℝ E,
      Measurable Φ ∧
      ∀ᵐ ω ∂γ, ∀ i : I, Φ ω (b i) = w i * ω i := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace E := (countable_hilbert_dual_topology b).1
  let γ := Measure.infinitePi (fun _ : I => gaussianReal 0 1)
  let S : Set (I → ℝ) := {ω | (∑' i, ENNReal.ofReal ((w i * ω i) ^ 2)) < ∞}
  have hS : MeasurableSet S := measurableSet_lt
    (Measurable.tsum fun i =>
      ((measurable_const.mul (measurable_pi_apply i)).pow_const 2).ennreal_ofReal)
    measurable_const
  -- All coordinates share one measurable full-measure square-summability event.
  have hsecond : ∀ i : I, Integrable (fun ω : I → ℝ => ω i ^ 2) γ ∧
      (∫ ω, ω i ^ 2 ∂γ) = 1 := by
    intro i
    have hlaw : HasLaw (fun ω : I → ℝ => ω i) (gaussianReal 0 1) γ :=
      ⟨(measurable_pi_apply i).aemeasurable,
        Measure.infinitePi_map_eval (fun _ : I => gaussianReal 0 1) i⟩
    exact hlaw.standard_gaussian_second_moment
  have hae : ∀ᵐ ω ∂γ, ω ∈ S := by
    filter_upwards [ae_summable_weighted_sq γ (fun i ω => ω i) w
      measurable_pi_apply hsecond hw] with ω hω
    exact hω.tsum_ofReal_lt_top
  let c : (I → ℝ) → I → ℝ := fun ω i => if ω ∈ S then w i * ω i else 0
  have hc (i : I) : Measurable (fun ω => c ω i) :=
    Measurable.ite hS (measurable_const.mul (measurable_pi_apply i)) measurable_const
  have hs (ω : I → ℝ) : Summable (fun i => c ω i ^ 2) := by
    by_cases hω : ω ∈ S
    · have ht := ENNReal.summable_toReal (ne_of_lt hω)
      simpa only [c, ite_eq_left hω, ENNReal.toReal_ofReal (sq_nonneg _)] using ht
    · simp only [c, ite_eq_right hω, zero_pow (by decide : 2 ≠ 0)]
      exact summable_zero
  -- Hilbert synthesis gives the norm limit of the masked finite sums.
  let a (ω : I → ℝ) : lp (fun _ : I => ℝ) 2 := ⟨c ω, by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs ω⟩
  let x (ω : I → ℝ) : E := b.repr.symm (a ω)
  have hx (ω : I → ℝ) : HasSum (fun i => c ω i • b i) (x ω) :=
    b.hasSum_repr_symm (a ω)
  have hm : Measurable x := by
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset I))
      (fun s => Finset.measurable_sum s fun i _ => (hc i).smul_const (b i))
    exact tendsto_pi_nhds.mpr hx
  -- Continuous Riesz representation transfers the limit to the strong dual.
  let Φ (ω : I → ℝ) := InnerProductSpace.toDual ℝ E (x ω)
  refine ⟨Φ, (InnerProductSpace.toDual ℝ E).continuous.measurable.comp hm, ?_⟩
  filter_upwards [hae] with ω hω i
  change inner ℝ (x ω) (b i) = w i * ω i
  rw [real_inner_comm, ← b.repr_apply_apply]
  change b.repr (b.repr.symm (a ω)) i = _
  rw [b.repr.apply_symm_apply]
  exact ite_eq_left hω

end HermiteSobolev
