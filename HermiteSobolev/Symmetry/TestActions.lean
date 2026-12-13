module

public import HermiteSobolev.Space.CoreIdentification
public import HermiteSobolev.Space.CoreNorms
public import HermiteSobolev.Space.SchwartzEmbedding
public import HermiteSobolev.Space.SobolevEquivalence
public import HermiteSobolev.Symmetry.SchwartzActions
public import HermiteSobolev.Frozen.Symmetry.TestActions
public import HermiteSobolev.Frozen.Symmetry.InverseSymmetry
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extension of the Schwartz symmetries to the Hermite–Sobolev space

Reflections preserve the oscillator norm `eq:norm2`, and negation preserves it
by linearity. The weighted norm equivalence `eq:SobWe` bounds the remaining
actions from `S7` in the Hermite–Sobolev norm. Extend the action and its literal
inverse from the dense Schwartz core, then extend their intertwining with the inclusion by
continuity. This supplies the test actions in `sec:WNsetting` using the
characterized Schwartz embedding and weighted norm equivalence.
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

private theorem norm_schwartz_eq_oscillator (J : SchwartzEmbedding) (f : Schwartz) :
    ‖J.val f‖ = ‖(oscillator (oscillator f)).toLp 2 volume‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [(SchwartzEmbedding.norm_sq_eq_integral_sq_oscillator_iterate_two J f).2]
  simpa only [sq_abs] using
    (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume)
      (oscillator (oscillator f))).2

private theorem norm_schwartzAction_of_commute (J : SchwartzEmbedding) (q : Symmetry)
    (hcomm : ∀ f : Schwartz, oscillator (schwartzAction q f) = schwartzAction q (oscillator f))
    (f : Schwartz) : ‖J.val (schwartzAction q f)‖ = ‖J.val f‖ := by
  -- Commute through both oscillator factors, then use the normalized L² isometry.
  rw [norm_schwartz_eq_oscillator, hcomm, hcomm,
    norm_toLp_schwartzAction, norm_schwartz_eq_oscillator]

/-- Time reflection preserves the core norm by oscillator commutation (eq:norm2). -/
theorem SchwartzEmbedding.norm_schwartzAction_timeReflection (J : SchwartzEmbedding) (f : Schwartz) :
    ‖J.val (schwartzAction .timeReflection f)‖ = ‖J.val f‖ :=
  norm_schwartzAction_of_commute J .timeReflection oscillator_schwartzAction_timeReflection f

/-- Space reflection preserves the core norm by oscillator commutation (eq:norm2). -/
theorem SchwartzEmbedding.norm_schwartzAction_spaceReflection (J : SchwartzEmbedding) (f : Schwartz) :
    ‖J.val (schwartzAction .spaceReflection f)‖ = ‖J.val f‖ :=
  norm_schwartzAction_of_commute J .spaceReflection oscillator_schwartzAction_spaceReflection f

/-- Negation preserves the core norm by linearity (eq:norm2, S7). -/
theorem SchwartzEmbedding.norm_schwartzAction_negation (J : SchwartzEmbedding) (f : Schwartz) :
    ‖J.val (schwartzAction .negation f)‖ = ‖J.val f‖ := by
  rw [schwartzAction_negation, map_neg, norm_neg]

/-- The actions in S7 extend uniquely to the Hermite–Sobolev space (sec:WNsetting). -/
theorem TestActions.exists_unique (ι : Inclusion) (U : L2Actions) :
    ∃! R : Symmetry → H ≃L[ℝ] H, IsTestAction ι U R := by
  classical
  obtain ⟨J₀, hJ₀, _⟩ := SchwartzEmbedding.exists_unique
  let J : SchwartzEmbedding := ⟨J₀, hJ₀⟩
  have hdense := SchwartzEmbedding.denseRange J
  have hweighted (q : Symmetry) :
      ∃ K : ℝ, ∀ f : Schwartz, ‖J.val (schwartzAction q f)‖ ≤ K * ‖J.val f‖ := by
    obtain ⟨c, C, hc, hC, hnorm⟩ := SchwartzEmbedding.norm_sq_equiv_weightedSobolev J
    obtain ⟨V, hformula, D, hD, henergy⟩ := exists_bounded_schwartz_action q
    have hV : V = schwartzAction q := by
      apply ContinuousLinearEquiv.ext
      funext f
      ext z
      exact (hformula f z).trans (schwartzAction_apply q f z).symm
    subst V
    refine ⟨Real.sqrt (C * D / c), ?_⟩
    intro f
    obtain ⟨E, hE, hlower, _⟩ := hnorm f
    obtain ⟨E', hE', _, hupper⟩ := hnorm (schwartzAction q f)
    have hsquare : ‖J.val (schwartzAction q f)‖ ^ 2 ≤ (C * D / c) * ‖J.val f‖ ^ 2 := by
      calc
        _ ≤ C * E' := hupper
        _ ≤ C * (D * E) := mul_le_mul_of_nonneg_left (henergy f E E' hE hE') hC.le
        _ = (C * D / c) * (c * E) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsquare
  have hbound (q : Symmetry) :
      ∃ K : ℝ, ∀ f : Schwartz, ‖J.val (schwartzAction q f)‖ ≤ K * ‖J.val f‖ := by
    -- Reflections and negation use exact norm preservation, as in eq:norm2.
    cases q with
    | timeReflection =>
      exact ⟨1, fun f => by rw [J.norm_schwartzAction_timeReflection, one_mul]⟩
    | spaceReflection =>
      exact ⟨1, fun f => by rw [J.norm_schwartzAction_spaceReflection, one_mul]⟩
    | negation =>
      exact ⟨1, fun f => by rw [J.norm_schwartzAction_negation, one_mul]⟩
    -- Shifts, shears and dilations use the two comparisons in eq:SobWe.
    | shift s y => exact hweighted (.shift s y)
    | shear s a => exact hweighted (.shear s a)
    | dilation α lam hα hlam => exact hweighted (.dilation α lam hα hlam)
  have hexists (q : Symmetry) :
      ∃ R : H ≃L[ℝ] H, ∀ f : H, ι.val (R f) = U.val q (ι.val f) := by
    let V := schwartzAction q
    have hright (f : Schwartz) : V (schwartzAction (inverseSymmetry q) f) = f := by
      ext z
      rw [schwartzAction_apply,
        show (schwartzAction (inverseSymmetry q) f : Plane → ℝ) =
          planeAction (inverseSymmetry q) f from funext (schwartzAction_apply _ f)]
      exact planeAction_inverse q f z
    have hinverse (f : Schwartz) : V.symm f = schwartzAction (inverseSymmetry q) f :=
      V.injective ((V.apply_symm_apply f).trans (hright f).symm)
    have hforward := hbound q
    have hbackward : ∃ K : ℝ, ∀ f : Schwartz, ‖J.val (V.symm f)‖ ≤ K * ‖J.val f‖ := by
      obtain ⟨K, hK⟩ := hbound (inverseSymmetry q)
      exact ⟨K, fun f => hinverse f ▸ hK f⟩
    -- Extend both bounded maps from range J; their inverse laws hold by density.
    let R : H ≃L[ℝ] H := V.toLinearEquiv.extend
      J.val.toLinearMap J.val.toLinearMap hdense hforward hdense hbackward
    have hcore (f : Schwartz) : R (J.val f) = J.val (V f) :=
      V.toLinearEquiv.extend_eq J.val.toLinearMap J.val.toLinearMap
        hdense hforward hdense hbackward f
    have hintertwine_core (f : Schwartz) :
        ι.val (R (J.val f)) = U.val q (ι.val (J.val f)) := by
      rw [hcore, Inclusion.apply_schwartzEmbedding ι J, Inclusion.apply_schwartzEmbedding ι J]
      exact schwartzAction_toLp U q f
    -- Continuity extends the intertwining from the dense Schwartz core to H.
    refine ⟨R, ?_⟩
    intro f
    exact hdense.induction_on f
      (isClosed_eq (ι.val.continuous.comp R.continuous)
        ((U.val q).continuous.comp ι.val.continuous)) hintertwine_core
  choose R hR using hexists
  refine ⟨R, hR, ?_⟩
  -- Inclusion injectivity makes the intertwining characterize every action.
  intro S hS
  funext q
  apply ContinuousLinearEquiv.ext
  funext f
  exact (Inclusion.continuous_injective_denseRange ι).2.1 ((hS q f).trans (hR q f).symm)

/-- The characterized test actions agree with the Schwartz actions on the core (S7). -/
theorem TestActions.apply_schwartzAction (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (J : SchwartzEmbedding) (q : Symmetry) (f : Schwartz) :
    R.val q (J.val f) = J.val (schwartzAction q f) := by
  apply (Inclusion.continuous_injective_denseRange ι).2.1
  rw [R.property, Inclusion.apply_schwartzEmbedding, Inclusion.apply_schwartzEmbedding, schwartzAction_toLp]

private theorem testAction_norm_of_core (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (q : Symmetry) (hcore : ∀ (J : SchwartzEmbedding) (f : Schwartz),
      ‖J.val (schwartzAction q f)‖ = ‖J.val f‖) (f : H) : ‖R.val q f‖ = ‖f‖ := by
  obtain ⟨J₀, hJ₀, _⟩ := SchwartzEmbedding.exists_unique
  let J : SchwartzEmbedding := ⟨J₀, hJ₀⟩
  -- The exact core equality is closed, so density extends it to the completed space.
  exact (SchwartzEmbedding.denseRange J).induction_on f
    (isClosed_eq (continuous_norm.comp (R.val q).continuous) continuous_norm)
    (fun g => by rw [R.apply_schwartzAction ι U J q g, hcore J g])

/-- Time reflection preserves the completed-space norm (eq:norm2, S7). -/
theorem TestActions.norm_timeReflection (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (f : H) : ‖R.val .timeReflection f‖ = ‖f‖ :=
  testAction_norm_of_core ι U R .timeReflection
    SchwartzEmbedding.norm_schwartzAction_timeReflection f

/-- Space reflection preserves the completed-space norm (eq:norm2, S7). -/
theorem TestActions.norm_spaceReflection (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (f : H) : ‖R.val .spaceReflection f‖ = ‖f‖ :=
  testAction_norm_of_core ι U R .spaceReflection
    SchwartzEmbedding.norm_schwartzAction_spaceReflection f

/-- Negation preserves the completed-space norm (eq:norm2, S7). -/
theorem TestActions.norm_negation (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (f : H) : ‖R.val .negation f‖ = ‖f‖ :=
  testAction_norm_of_core ι U R .negation SchwartzEmbedding.norm_schwartzAction_negation f

/-- The unique test actions extending the symmetries of S7 (sec:WNsetting). -/
theorem exists_unique_test_actions_provider (ι : Inclusion) (U : L2Actions) :
    ∃! R : Symmetry → H ≃L[ℝ] H, IsTestAction ι U R :=
  TestActions.exists_unique ι U

end HermiteSobolev

end

end
