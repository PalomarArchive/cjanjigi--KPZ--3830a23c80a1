module

public import KPZErgodicity.Main.StrictEdges.BackwardKernelComparison

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- The recovery identity constructs the unique `is_busemann_backward_kernel` witness
used by `busemann_backward_kernel_slope_cdf` and `busemann_backward_kernel_terminal_cdf`.
Label: `busemann-backward-kernel-existence`. No manuscript was checked. -/
theorem busemann_backward_kernel_exists_unique
    (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (r t y : ℝ) (hrt : r < t)
    (ha : ∀ p q u : ℝ × ℝ, b lam sig (p,q) + b lam sig (q,u) = b lam sig (p,u))
    (hrec : let g := signedRecoveryIntegrand z (b lam sig) t y r t y hrt
      Integrable g ∧ 0 < ∫ w, g w ∧
        Real.exp (b lam sig ((t,y),(t,y))) = ∫ w, g w) :
    ∃! Q : ProbabilityMeasure ℝ, is_busemann_backward_kernel z b lam sig r t hrt y Q := by
  -- Additivity identifies the diagonal and the recovery integral.
  have hdiag : b lam sig ((t,y),(t,y)) = 0 := by
    have h := ha (t,y) (t,y) (t,y)
    linarith
  have hi : Integrable (busemannBackwardDensity z b lam sig r t hrt y) := hrec.1
  have hint : ∫ w, busemannBackwardDensity z b lam sig r t hrt y w = 1 := by
    simpa [hdiag, busemannBackwardDensity] using hrec.2.2.symm
  -- Continuity of the Green and cocycle factors gives measurability.
  have hg : Continuous (fun w : ℝ => AppendixC.green z r w t y hrt) := by
    have hf : Continuous (fun w : ℝ => z (⟨(r, w, t, y), hrt.le⟩, (1 : ℝ))) := by
      apply z.continuous.comp
      fun_prop
    have hh : Continuous (fun w : ℝ => GreensCDRP.heat (t - r) (y - w)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hh.mul hf
  have hc : Continuous (fun w : ℝ => b lam sig ((t,y),(r,w))) := by
    apply (b lam sig).continuous.comp
    fun_prop
  have hm : Measurable (busemannBackwardDensity z b lam sig r t hrt y) :=
    (hg.mul (Real.continuous_exp.comp hc)).measurable
  -- The rank-one determinant makes the density nonnegative.
  have hn (w : ℝ) : 0 ≤ busemannBackwardDensity z b lam sig r t hrt y w := by
    have h := hz 1 (by decide) r t hrt 1 (fun _ => y) (fun _ => w)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim _ _)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim _ _)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green z r w t y hrt)) at h
    rw [Matrix.det_fin_one] at h
    change 0 ≤ AppendixC.green z r w t y hrt * Real.exp (b lam sig ((t,y),(r,w)))
    exact mul_nonneg h.le (Real.exp_pos _).le
  -- Convert the actual integral to the total mass of the density measure.
  let m : Measure ℝ := volume.withDensity
    (fun w => ENNReal.ofReal (busemannBackwardDensity z b lam sig r t hrt y w))
  have hmass : m Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ⟨hm.aestronglyMeasurable, hi.2⟩ (Filter.Eventually.of_forall hn), hint]
    simp
  let Q : ProbabilityMeasure ℝ := ⟨m, ⟨hmass⟩⟩
  refine ⟨Q, ⟨hi, rfl⟩, ?_⟩
  -- The predicate fixes the underlying measure, hence the witness.
  intro Q' hQ'
  apply ProbabilityMeasure.toMeasure_injective
  exact hQ'.2.trans rfl

end KPZErgodicity
