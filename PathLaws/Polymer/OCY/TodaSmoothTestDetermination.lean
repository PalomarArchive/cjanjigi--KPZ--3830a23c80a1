module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Set MeasureTheory ENNReal NNReal
open scoped ContDiff

namespace PathLaws

/-- Smooth compactly supported real tests determine finite Borel measures on a
finite-dimensional real normed space. This is the all-orders version of
`measure_eq_of_nonneg_compact_c1_integrals`. -/
theorem measure_eq_of_smooth_compact_integrals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ht : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable f μ ∧ Integrable f ν ∧ (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  -- Compact cutoffs bound the measure of each compact subset of an open set.
  have hle : ∀ (ρ σ : Measure E) [IsFiniteMeasure ρ] [IsFiniteMeasure σ],
      (∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        (∫ x, f x ∂ρ) = ∫ x, f x ∂σ) →
      ∀ O : Set E, IsOpen O → ρ O ≤ σ O := by
    intro ρ σ _ _ heq O hO
    rw [hO.measure_eq_iSup_isCompact ρ]
    refine iSup_le fun K => iSup_le fun hKO => iSup_le fun hK => ?_
    obtain ⟨V, hV, hKV, hVO, hVc⟩ :=
      exists_open_between_and_isCompact_closure hK hO hKO
    obtain ⟨f, hfd, hfr, hfs, hfK⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
    have hfc : HasCompactSupport f := by
      change IsCompact (closure (Function.support f))
      rw [hfs]
      exact hVc
    have hfsO : tsupport f ⊆ O := by
      change closure (Function.support f) ⊆ O
      rw [hfs]
      exact hVO
    have hfn : ∀ x, 0 ≤ f x := fun x => (hfr (mem_range_self x)).1
    have hfiρ : Integrable f ρ := hfd.continuous.integrable_of_hasCompactSupport hfc
    have hfiσ : Integrable f σ := hfd.continuous.integrable_of_hasCompactSupport hfc
    -- The cutoff lies between the indicators of the compact set and the open set.
    calc
      ρ K = ∫⁻ x, K.indicator 1 x ∂ρ := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ρ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K
        · simp only [indicator_of_mem hx, Pi.one_apply, (hfK x).mp hx,
            ENNReal.ofReal_one, le_refl]
        · simp only [indicator_of_notMem hx, zero_le]
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂σ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hfiρ (.of_forall hfn),
          ← ofReal_integral_eq_lintegral_ofReal hfiσ (.of_forall hfn), heq f hfd hfc]
      _ ≤ ∫⁻ x, O.indicator 1 x ∂σ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ O
        · simpa only [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one] using
            (hfr (mem_range_self x)).2
        · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hfsO h))
          simp only [indicator_of_notMem hx, hf0, ENNReal.ofReal_zero, le_refl]
      _ = σ O := lintegral_indicator_one hO.measurableSet
  -- Inner regularity gives equality on open sets, which generate the Borel sets.
  have hopen : ∀ O : Set E, IsOpen O → μ O = ν O := by
    intro O hO
    exact le_antisymm (hle μ ν (fun f hd hc => (ht f hd hc).2.2) O hO)
      (hle ν μ (fun f hd hc => (ht f hd hc).2.2.symm) O hO)
  exact ext_of_generate_finite {s : Set E | IsOpen s}
    BorelSpace.measurable_eq isPiSystem_isOpen hopen (hopen univ isOpen_univ)

end PathLaws
