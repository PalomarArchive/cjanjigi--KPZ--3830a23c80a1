module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsQInvariant

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ExtremeDecomposition

private theorem invariant_indicator_ae {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : MarkovKernel Ω) (B : Set Ω) (hB : IsQInvariant Q B) (ω : Ω) :
    ∀ᵐ x ∂(Q.val ω), B.indicator (fun _ => (1 : ℝ)) x =
      B.indicator (fun _ => (1 : ℝ)) ω := by
  classical
  let : IsMarkovKernel Q.val := Q.property
  by_cases hω : ω ∈ B
  · -- The complement has zero row mass when the starting point is in the event.
    have hBc : IsQInvariant Q Bᶜ := by
      refine ⟨hB.1.compl, fun x => ⟨(integrable_const (1 : ℝ)).indicator hB.1.compl, ?_⟩⟩
      have heq : Bᶜ.indicator (fun _ => (1 : ℝ)) =
          fun y => 1 - B.indicator (fun _ => (1 : ℝ)) y := by
        funext y
        by_cases hy : y ∈ B <;> simp [hy]
      rw [heq, integral_sub (integrable_const 1) (hB.2 x).1,
        integral_const, (hB.2 x).2.symm]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hz : ∫ x, Bᶜ.indicator (fun _ => (1 : ℝ)) x ∂(Q.val ω) = 0 := by
      rw [← (hBc.2 ω).2]
      simp [hω]
    have ha := (integral_eq_zero_iff_of_nonneg
      (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x) (hBc.2 ω).1).mp hz
    filter_upwards [ha] with x hx
    by_cases hxB : x ∈ B
    · simp [hxB, hω]
    · simp [hxB] at hx
  · -- Outside the event its indicator has zero integral and vanishes almost surely.
    have hz : ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂(Q.val ω) = 0 := by
      rw [← (hB.2 ω).2]
      simp [hω]
    have ha := (integral_eq_zero_iff_of_nonneg
      (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x) (hB.2 ω).1).mp hz
    filter_upwards [ha] with x hx
    rw [Set.indicator_of_notMem hω]
    exact hx

private theorem invariant_measurable_ae {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (m₀ : MeasurableSpace Ω)
    (hinv : ∀ B : Set Ω, MeasurableSet[m₀] B → @IsQInvariant Ω m Q B)
    (g : Ω → ℝ) (hg : Measurable[m₀] g) (ω : Ω) :
    ∀ᵐ x ∂(Q.val ω), g x = g ω := by
  classical
  -- Extend the indicator assertion to simple functions, then pointwise limits.
  apply @StronglyMeasurable.induction Ω ℝ m₀ _ _
    (fun u _ => ∀ᵐ x ∂(Q.val ω), u x = u ω) ?_ ?_ ?_ g hg.stronglyMeasurable
  · intro c B hB
    filter_upwards [@invariant_indicator_ae Ω m Q B (hinv B hB) ω] with x hx
    have heq : (x ∈ B) ↔ (ω ∈ B) := by
      by_cases hxB : x ∈ B <;> by_cases hωB : ω ∈ B <;> simp_all
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem (heq.mp hxB)]
    · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem (mt heq.mpr hxB)]
  · intro u v _ _ _ _ hu hv
    filter_upwards [hu, hv] with x hx hy
    exact congrArg₂ (· + ·) hx hy
  · intro u v _ _ hu huv
    filter_upwards [ae_all_iff.mpr hu] with x hx
    exact tendsto_nhds_unique (huv x) ((huv ω).congr (fun n => (hx n).symm))

/-- Dynkin Lemma 3.1, (3.18): a bounded function measurable for an invariant
field can be pulled out of the kernel integral. -/
theorem invariantField_pullout_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (m₀ : MeasurableSpace Ω) (hm₀ : m₀ ≤ m)
    (hinv : ∀ A : Set Ω, MeasurableSet[m₀] A → @IsQInvariant Ω m Q A)
    (f g : Ω → ℝ) (hf : IsBoundedMeasurable m f) (hg : IsBoundedMeasurable m₀ g) :
    ∃ Qf Qgf : Ω → ℝ, @KernelActsOnFunction Ω m Q f Qf ∧
      @KernelActsOnFunction Ω m Q (fun ω => g ω * f ω) Qgf ∧
      ∀ ω : Ω, Qgf ω = g ω * Qf ω := by
  let : IsMarkovKernel Q.val := Q.property
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  -- Bounded measurable tests are integrable in every probability row.
  have hfint (ω : Ω) : Integrable f (Q.val ω) :=
    ⟨hf.1.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _
      (fun x => (Real.norm_eq_abs (f x)).trans_le (hC x)))⟩
  have hgfint (ω : Ω) : Integrable (fun x => g x * f x) (Q.val ω) := by
    refine ⟨((hg.1.mono hm₀ le_rfl).mul hf.1).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := D * C) (ae_of_all _ ?_)⟩
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hD x) (hC x) (abs_nonneg _) ((abs_nonneg _).trans (hD x))
  refine ⟨(fun ω => ∫ x, f x ∂(Q.val ω)),
    (fun ω => ∫ x, g x * f x ∂(Q.val ω)),
    (fun ω => ⟨hfint ω, rfl⟩), (fun ω => ⟨hgfint ω, rfl⟩), ?_⟩
  intro ω
  -- Simple approximation makes the field-measurable factor constant in this row.
  calc
    (∫ x, g x * f x ∂(Q.val ω)) = ∫ x, g ω * f x ∂(Q.val ω) := by
      apply integral_congr_ae
      filter_upwards [@invariant_measurable_ae Ω m Q m₀ hinv g hg.1 ω] with x hx
      rw [hx]
    _ = g ω * ∫ x, f x ∂(Q.val ω) := integral_const_mul _ _

end ExtremeDecomposition

end
