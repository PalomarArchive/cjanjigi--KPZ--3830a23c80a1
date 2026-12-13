module

public import PathLaws.Polymer.OCY.TodaRemoveSpatialCutoff
public import PathLaws.Polymer.OCY.TodaSmoothTestDetermination

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ContDiff Topology NNReal

namespace PathLaws.Polymer.OCY

/-- The actual finite-start joint semigroup and normalized Toda row-link satisfy
O’Connell, Proposition 8.1, as an equality of composed kernels. The witnesses
are those of `exists_toda_row_link_backward_identity`; their formulas are the
finite-start joint law and the actual upper Whittaker Doob law. -/
theorem exists_toda_row_link_kernel_equality (n : ℕ)
    (W : ProbabilityMeasure (ContinuousMap ℝ≥0 ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    let U := TodaState (n + 1)
    let V := TodaState n
    ∃ ψU : U → ℝ, ContDiff ℝ ∞ ψU ∧ (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      ∃ K : ℝ≥0 → Kernel U U, is_conservative_transition_semigroup (n + 1) K ∧
        (∀ (t : ℝ≥0) (x : U),
          (∀ w : InputPaths (n + 1), IntervalIntegrable (fun s : ℝ =>
            ∑ i : Fin (n + 1), Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          K t x = Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
            ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
              (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
                Real.exp ((x i.succ + w i.succ s.toNNReal) -
                  (x i.castSucc + w i.castSucc s.toNNReal)))) *
                ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
        (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
          (Real.exp (-∑ i : Fin (n + 1),
            (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / ψU x))).map
              (fun y => (x, y))) ∧
        ∀ T : ℝ≥0, Kernel.comp (P T) Λ = Kernel.comp Λ (K T) := by
  classical
  intro ψ P U V
  -- The accepted cutoff-free comparison selects the common witnesses and all their
  -- law representations, along with equality on every smooth compact test.
  obtain ⟨ψU, hψU, hwhittaker, K, hsem, hK, Λ, hΛ, hlink, hcompare⟩ :=
    exists_toda_row_link_backward_identity n W hW
  refine ⟨ψU, hψU, hwhittaker, K, hsem, hK, Λ, hΛ, hlink, ?_⟩
  intro T
  by_cases hT : T = 0
  · subst T
    -- At time zero both accepted semigroups are identity kernels.
    have hPzero : P 0 = Kernel.id :=
      (Classical.choose_spec (exists_finite_start_toda_row_lift_joint_dynkin n W hW)).2.1
    rw [hPzero, hsem.2.1, Kernel.id_comp, Kernel.comp_id]
  · have hTpos : 0 < (T : ℝ) := by
      have hT' : 0 < T := pos_iff_ne_zero.mpr hT
      exact_mod_cast hT'
    -- Determine each pair of row laws from the cutoff-free smooth-test equality.
    apply Kernel.ext
    intro x
    let : IsMarkovKernel (P T) :=
      (Classical.choose_spec (exists_finite_start_toda_row_lift_joint_dynkin n W hW)).1 T
    let : IsMarkovKernel Λ := hΛ
    let : IsMarkovKernel (K T) := hsem.1 T
    have hprobLeft : IsProbabilityMeasure ((Kernel.comp (P T) Λ) x) := by
      infer_instance
    have hprobRight : IsProbabilityMeasure ((Kernel.comp Λ (K T)) x) := by
      infer_instance
    let := hprobLeft
    let := hprobRight
    apply PathLaws.measure_eq_of_smooth_compact_integrals
    intro f hf hfc
    have hintLeft : Integrable f ((Kernel.comp (P T) Λ) x) :=
      hf.continuous.integrable_of_hasCompactSupport hfc
    have hintRight : Integrable f ((Kernel.comp Λ (K T)) x) :=
      hf.continuous.integrable_of_hasCompactSupport hfc
    exact ⟨hintLeft, hintRight,
      (by simpa only [P] using (hcompare f hf hfc T hTpos x).2.2)⟩

end PathLaws.Polymer.OCY
