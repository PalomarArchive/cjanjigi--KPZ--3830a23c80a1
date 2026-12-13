module

public import HermiteSobolev.Mixing.CorrelationCriterion
public import HermiteSobolev.Mixing.AffineDecay
public import HermiteSobolev.Symmetry.Invariance
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Frozen.ProbabilitySpace.SymmetryGroup

/-! # Mixing of shifts and shears

The inverse test action identifies evaluation correlations with L² correlations.
Their decay gives strong mixing on the completion by `prop:mixing` in
`sec:WNsetting`.
-/

@[expose] public section

noncomputable section
namespace HermiteSobolev
open MeasureTheory Filter
open scoped Topology

private theorem completed_evaluation_covariance (ι : Inclusion) (μ : CanonicalMeasure ι)
    (f g : H) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    Integrable (fun φ => evaluation f φ * evaluation g φ) (completedMeasure μ.val) ∧
    (∫ φ, evaluation f φ * evaluation g φ ∂completedMeasure μ.val) =
      inner ℝ (ι.val f) (ι.val g) := by
  have hle : instMeasurableSpaceHDual ≤ completedSigma μ.val :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : (completedMeasure μ.val).trim hle = μ.val := completion_trim μ.val
  have hcov := (CanonicalMeasure.evaluation_laws ι μ).2.2 f g
  have hsm : StronglyMeasurable (fun φ => evaluation f φ * evaluation g φ) :=
    ((measurable_evaluation f).mul (measurable_evaluation g)).stronglyMeasurable
  constructor
  · apply integrable_of_integrable_trim hle
    rw [htrim]
    exact hcov.1
  · rw [integral_trim (μ := completedMeasure μ.val) hle hsm, htrim]
    exact hcov.2

private theorem generator_evaluation_iterate
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q)
    (q : Symmetry) (n : ℕ) (g : H) (φ : HDual) :
    evaluation g ((⇑(G q))^[n] φ) =
      evaluation ((⇑(R.val (inverseSymmetry q)))^[n] g) φ := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hone (ψ : HDual) : evaluation g (G q ψ) =
        evaluation (R.val (inverseSymmetry q) g) ψ := by
      change ((G q).toContinuousLinearMap ψ) g = _
      rw [hG q]
      rfl
    rw [hone, ih, Function.iterate_succ_apply]

private theorem inclusion_test_iterate
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (q : Symmetry) (n : ℕ) (g : H) :
    ι.val ((⇑(R.val q))^[n] g) = (⇑(U.val q))^[n] (ι.val g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', R.property, ih]

/-- Shifts and shears are strongly mixing on the completed canonical law
(`prop:mixing`, `sec:WNsetting`). -/
theorem canonical_generator_mixing
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι)
    (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    let P := completedMeasure μ.val
    (∀ s y : ℝ, (s, y) ≠ (0, 0) → IsStronglyMixing P (G (.shift s y))) ∧
    (∀ s a : ℝ, a ≠ 0 → IsStronglyMixing P (G (.shear s a))) := by
  -- Pull the iterates back to tests, and use the canonical covariance law.
  have hcov (q : Symmetry) (f g : H) (n : ℕ) :=
    completed_evaluation_covariance ι μ f ((⇑(R.val (inverseSymmetry q)))^[n] g)
  let : MeasurableSpace HDual := completedSigma μ.val
  let P := completedMeasure μ.val
  have hmix (q : Symmetry)
      (hdecay : ∀ f g : L2, Tendsto
        (fun n : ℕ => inner ℝ ((⇑(U.val (inverseSymmetry q)))^[n] g) f)
        atTop (𝓝 0)) : IsStronglyMixing P (G q) := by
    -- A generator belongs to the generated group and preserves the completion.
    have hpres := generated_dual_group_measurePreserving_completion ι U R μ G hG
      (G q).toHomeomorph
      (Subgroup.subset_closure (Set.mem_range_self q))
    apply CanonicalMeasure.isStronglyMixing_of_vanishing_evaluation_correlations ι μ
      (G q).toContinuousLinearMap (G q).bijective hpres
    intro f g
    have heq (n : ℕ) :
        (fun φ => evaluation f φ * evaluation g (((G q).toContinuousLinearMap^[n]) φ)) =
        (fun φ => evaluation f φ *
          evaluation ((⇑(R.val (inverseSymmetry q)))^[n] g) φ) := by
      funext φ
      rw [show ((G q).toContinuousLinearMap : HDual → HDual) = ⇑(G q) from rfl,
        generator_evaluation_iterate ι U R G hG]
    constructor
    · intro n
      rw [heq n]
      exact (hcov q f g n).1
    · -- Swapping the two tests puts the iterated test first, as in the source.
      -- Dual pullback uses the inverse shift (-s, -y) or shear (s, -a) from S9.
      have hint (n : ℕ) :
          (∫ φ, evaluation f φ * evaluation g (((G q).toContinuousLinearMap^[n]) φ) ∂P) =
          inner ℝ ((⇑(U.val (inverseSymmetry q)))^[n] (ι.val g)) (ι.val f) := by
        rw [heq n, (hcov q f g n).2, inclusion_test_iterate, real_inner_comm]
      change Tendsto (fun n : ℕ => ∫ φ, evaluation f φ *
        evaluation g (((G q).toContinuousLinearMap^[n]) φ) ∂P) atTop (𝓝 0)
      simp_rw [hint]
      exact hdecay (ι.val f) (ι.val g)
  -- Apply L² decay to the inverse shift and inverse shear parameters.
  constructor
  · intro s y hsy
    apply hmix (.shift s y)
    intro f g
    apply L2Actions.tendsto_inner_iterate_shift_zero U g f (-s) (-y)
    intro he
    apply hsy
    have hs := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    exact Prod.ext (neg_eq_zero.mp hs) (neg_eq_zero.mp hy)
  · intro s a ha
    apply hmix (.shear s a)
    intro f g
    exact L2Actions.tendsto_inner_iterate_shear_zero U g f s (-a) (neg_ne_zero.mpr ha)

end HermiteSobolev
end
