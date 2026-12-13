module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology

/-!
# CKPZTopologyEq

txt:ckpz-convergence@414 (arXiv:2208.11255v3, line 414): ckpzTopology is the coarsest topology on
CKPZ making f ↦ f continuous into C(ℝ,ℝ) with its compact-open topology (uniform convergence on
compact sets, line 2587) and making f ↦ ∫ e^{f(x)−ax²} dx = ∫ exp(-a x²) e^{f(x)} dx continuous
for every a > 0; and every such integrand is integrable. Line 414 describes convergence in this
topology; it is stated as this equality of topologies (author decision Q2, Run 042). A new
statement from prose. The integrability conjunct follows the Run 019 policy.
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem ckpz_topology_eq_inf_compact_open_gaussian_integrals :
    (∀ f : ↥ckpz, ∀ a : ℝ, 0 < a →
      Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x))) ∧
    ckpzTopology =
    (TopologicalSpace.induced
        (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) inferInstance ⊓
      ⨅ a : {a : ℝ // 0 < a},
        TopologicalSpace.induced
          (fun f : ↥ckpz => ∫ x : ℝ,
            Real.exp (-(a.1 * x ^ 2)) * Real.exp (f.1 x)) inferInstance) := by
  refine ⟨fun f a ha => ⟨?_, ?_⟩, ?_⟩
  · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).mul
      (Real.continuous_exp.comp f.2.1)).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact f.2.2 a ha
  · let F : ↥ckpz → C(ℝ, ℝ) := fun f => ⟨f.1, f.2.1⟩
    let E : C(ℝ, ℝ) := ⟨Real.exp, Real.continuous_exp⟩
    let E' : C(ℝ, ℝ) := ⟨fun y => (Real.exp y)⁻¹,
      Real.continuous_exp.inv₀ fun y => (Real.exp_pos y).ne'⟩
    have hE : TopologicalSpace.induced F inferInstance =
        TopologicalSpace.induced (ContinuousMap.comp E ∘ F) inferInstance := by
      rw [← induced_compose,
        ← (ContinuousMap.isInducing_postcomp E Real.isOpenEmbedding_exp.isInducing).eq_induced]
    have hE' : TopologicalSpace.induced F inferInstance ≤
        TopologicalSpace.induced (ContinuousMap.comp E' ∘ F) inferInstance := by
      rw [← induced_compose]
      exact induced_mono (ContinuousMap.continuous_postcomp E').le_induced
    unfold ckpzTopology cicmTopology
    rw [induced_inf, induced_inf, induced_iInf, induced_compose, induced_compose]
    simp only [induced_compose]
    congr 1
    exact le_antisymm (inf_le_left.trans hE.ge) (le_inf hE.le hE')

end GreensCDRP.Provider

end
