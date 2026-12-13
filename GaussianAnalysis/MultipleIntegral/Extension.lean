module
public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
import GaussianAnalysis.MultipleIntegral.Synthesis
import GaussianAnalysis.MultipleIntegral.OffDiagonalDensity
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Run 080 intake: ga_I3

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.MultipleIntegral.Extension`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-I); the calibration is conditional on ga_D and written in the audit
-/

public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

theorem exists_isOffDiagonalMultipleWienerIntegral_succ {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W) (k : ℕ) :
    ∃ I : Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => μ)) →L[ℝ] Lp ℝ 2 P,
      IsOffDiagonalMultipleWienerIntegral μ P W (k + 1) I ∧
      ‖I‖ ≤ Real.sqrt (Nat.factorial (k + 1)) := by
  classical
  -- disjoint-box data: a family of sets with all the side conditions of the off-diagonal rule
  let D := {A : Fin (k + 1) → Set T // (∀ i, MeasurableSet (A i)) ∧ (∀ i, μ (A i) ≠ ∞) ∧
      (Measure.pi (fun _ : Fin (k + 1) => μ)) (Set.univ.pi A) ≠ ∞ ∧
      Pairwise (Function.onFun Disjoint A)}
  let ind : D → Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => μ)) := fun d =>
    indicatorConstLp 2 (MeasurableSet.univ_pi d.2.1) d.2.2.2.1 (1 : ℝ)
  -- the L²(P) class of each elementary product, from the synthesis bound with one summand
  have hY0 : ∀ d : D, ∃ Y : Lp ℝ 2 P, (Y : Ω → ℝ) =ᵐ[P]
      fun ω => ∏ i, W (indicatorConstLp 2 (d.2.1 i) (d.2.2.1 i) (1 : ℝ)) ω := by
    intro d
    obtain ⟨Y, hY, -⟩ := exists_bounded_offDiagonal_synthesis μ P W hW (k + 1) 1
      (fun _ => 1) (fun _ => d.1) (fun _ => d.2.1) (fun _ => d.2.2.1)
      (fun _ => d.2.2.2.2) (fun _ => ind d) (fun _ => indicatorConstLp_coeFn)
    refine ⟨Y, hY.trans (Eventually.of_forall fun ω => ?_)⟩
    simp
  choose Φ₀ hΦ₀ using hY0
  let e : (D →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => μ)) :=
    Finsupp.linearCombination ℝ ind
  let f : (D →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P := Finsupp.linearCombination ℝ Φ₀
  -- density of the span of the disjoint-box indicators
  have hdense : DenseRange e := by
    have hD := dense_span_offDiagonal_indicator μ hμ (k + 1)
    have hrange : Set.range ind =
        {g : Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => μ)) |
          ∃ (A : Fin (k + 1) → Set T) (hA : ∀ i, MeasurableSet (A i))
            (_ : ∀ i, μ (A i) ≠ ∞)
            (hAp : (Measure.pi (fun _ : Fin (k + 1) => μ)) (Set.univ.pi A) ≠ ∞),
            Pairwise (Function.onFun Disjoint A) ∧
            g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)} := by
      ext g
      constructor
      · rintro ⟨d, rfl⟩
        exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2, rfl⟩
      · rintro ⟨A, hA, hAf, hAp, hd, rfl⟩
        exact ⟨⟨A, hA, hAf, hAp, hd⟩, rfl⟩
    have hspan : Set.range e =
        (Submodule.span ℝ (Set.range ind) : Set (Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => μ)))) := by
      rw [← Finsupp.range_linearCombination]
      rfl
    rw [DenseRange, hspan, hrange]
    exact hD
  -- the synthesis bound on every finite combination
  have hbound : ∀ x : D →₀ ℝ, ‖f x‖ ≤ Real.sqrt (Nat.factorial (k + 1)) * ‖e x‖ := by
    intro x
    let s := x.support
    let q : Fin s.card ≃ s := s.equivFin.symm
    obtain ⟨Y, hY, hYb⟩ := exists_bounded_offDiagonal_synthesis μ P W hW (k + 1) s.card
      (fun r => x (q r)) (fun r => (q r).1.1) (fun r => (q r).1.2.1) (fun r => (q r).1.2.2.1)
      (fun r => (q r).1.2.2.2.2) (fun r => ind (q r)) (fun _ => indicatorConstLp_coeFn)
    have hex : e x = ∑ r, x (q r) • ind (q r) := by
      simp only [e, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [← Finset.sum_coe_sort s]
      exact (Equiv.sum_comp q (fun d : s => x d • ind d)).symm
    have hfx : f x = ∑ r, x (q r) • Φ₀ (q r) := by
      simp only [f, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [← Finset.sum_coe_sort s]
      exact (Equiv.sum_comp q (fun d : s => x d • Φ₀ d)).symm
    have hfY : f x = Y := by
      rw [hfx]
      apply Lp.ext
      have hall : ∀ᵐ ω ∂P, ∀ r : Fin s.card, (Φ₀ (q r) : Ω → ℝ) ω =
          ∏ i, W (indicatorConstLp 2 ((q r).1.2.1 i) ((q r).1.2.2.1 i) (1 : ℝ)) ω :=
        ae_all_iff.mpr fun r => hΦ₀ (q r)
      filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset (Fin s.card))
          (fun r => x (q r) • Φ₀ (q r)), hY, hall,
        ae_all_iff.mpr fun r : Fin s.card => Lp.coeFn_smul (x (q r)) (Φ₀ (q r))]
        with ω h1 h2 h3 h4
      rw [h1, h2, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [h4 r, Pi.smul_apply, smul_eq_mul, h3 r]
    rw [hfY, hex]
    exact hYb
  refine ⟨f.extendOfNorm e, ?_, ?_⟩
  · intro A hA hAf hAp hd
    let d : D := ⟨A, hA, hAf, hAp, hd⟩
    have h1 : e (Finsupp.single d 1) = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ) := by
      simp only [e, Finsupp.linearCombination_single, one_smul]
      rfl
    rw [← h1, LinearMap.extendOfNorm_eq hdense ⟨_, hbound⟩]
    simp only [f, Finsupp.linearCombination_single, one_smul]
    exact hΦ₀ d
  · exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      (LinearMap.norm_extendOfNorm_apply_le hdense _ hbound)

end GaussianAnalysis
end
