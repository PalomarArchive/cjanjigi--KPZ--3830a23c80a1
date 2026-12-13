module

public import HermiteSobolev.Symmetry.SchwartzEstimates
public import HermiteSobolev.Symmetry.L2Actions
public import HermiteSobolev.Frozen.Hermite.Oscillator
public import HermiteSobolev.Frozen.Symmetry.PlaneAction

/-!
# Affine symmetries on the Schwartz core

The six operators in `S7` act by invertible affine precomposition and a nonzero
scalar amplitude. The coordinate chain rule and affine change of variables bound
the weighted Sobolev quantity from `eq:SobWe` on the Schwartz core. This supplies
the core actions used in `sec:WNsetting`.
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory
open SchwartzAction

private def triangularEquiv (u v w : ℝ) (hu : u ≠ 0) (hw : w ≠ 0) :
    Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (u * z.1, v * z.1 + w * z.2)
      invFun := fun z => (u⁻¹ * z.1, w⁻¹ * (z.2 - v * (u⁻¹ * z.1)))
      map_add' := by intros; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := by
        intros
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
      left_inv := by
        intro z
        ext <;> dsimp
        · field_simp
        · field_simp; ring
      right_inv := by
        intro z
        ext <;> dsimp
        · field_simp
        · field_simp; ring }

private theorem triangularEquiv_apply (u v w : ℝ) (hu : u ≠ 0) (hw : w ≠ 0) (z : Plane) :
    triangularEquiv u v w hu hw z = (u * z.1, v * z.1 + w * z.2) := rfl

private theorem exists_affine_formula (q : Symmetry) :
    ∃ (A : Plane ≃L[ℝ] Plane) (b : Plane) (c : ℝ), c ≠ 0 ∧
      ∀ (f : Plane → ℝ) (z : Plane), c * f (A z + b) = planeAction q f z := by
  cases q with
  | shift s y =>
    refine ⟨ContinuousLinearEquiv.refl ℝ Plane, (s, y), 1, one_ne_zero, ?_⟩
    intro f z
    simp only [ContinuousLinearEquiv.refl_apply, one_mul, planeAction]
    rfl
  | shear s a =>
    refine ⟨triangularEquiv 1 a 1 one_ne_zero one_ne_zero, (0, -a * s),
      1, one_ne_zero, ?_⟩
    intro f z
    simp only [triangularEquiv_apply, one_mul, planeAction, Prod.mk_add_mk, add_zero]
    apply congrArg f
    apply Prod.ext
    · rfl
    · dsimp
      ring
  | timeReflection =>
    refine ⟨triangularEquiv (-1) 0 1 (by norm_num) one_ne_zero, 0, 1, one_ne_zero, ?_⟩
    intro f z
    simp only [triangularEquiv_apply, one_mul, planeAction, add_zero,
      zero_mul, neg_one_mul, zero_add]
  | spaceReflection =>
    refine ⟨triangularEquiv 1 0 (-1) one_ne_zero (by norm_num), 0, 1, one_ne_zero, ?_⟩
    intro f z
    simp only [triangularEquiv_apply, one_mul, planeAction, add_zero,
      zero_mul, neg_one_mul, zero_add]
  | dilation α lam hα hlam =>
    refine ⟨triangularEquiv α 0 lam hα.ne' hlam.ne', 0, Real.sqrt (α * lam),
      (Real.sqrt_pos.2 (mul_pos hα hlam)).ne', ?_⟩
    intro f z
    simp only [triangularEquiv_apply, planeAction, add_zero, zero_mul, zero_add]
  | negation =>
    refine ⟨ContinuousLinearEquiv.refl ℝ Plane, 0, -1, by norm_num, ?_⟩
    intro f z
    simp only [ContinuousLinearEquiv.refl_apply, add_zero, neg_one_mul, planeAction]

private def scaledPullbackEquiv (A : Plane ≃L[ℝ] Plane) (b : Plane)
    (c : ℝ) (hc : c ≠ 0) : Schwartz ≃L[ℝ] Schwartz :=
  ContinuousLinearEquiv.equivOfInverse (c • pullback A b)
    (c⁻¹ • pullback A.symm (-A.symm b))
    (by
      intro f
      ext z
      simp only [smul_apply, pullback_apply, smul_eq_mul,
        map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply, add_assoc, neg_add_cancel, add_zero,
        inv_mul_cancel_left₀ hc])
    (by
      intro f
      ext z
      simp only [smul_apply, pullback_apply, smul_eq_mul,
        map_add, ContinuousLinearEquiv.symm_apply_apply, add_neg_cancel_right,
        mul_inv_cancel_left₀ hc])

/-- Each generator is a Schwartz automorphism with its pointwise formula (S7). -/
theorem exists_unique_schwartz_action (q : Symmetry) :
    ∃! V : Schwartz ≃L[ℝ] Schwartz,
      ∀ (f : Schwartz) (z : Plane), V f z = planeAction q f z := by
  obtain ⟨A, b, c, hc, hformula⟩ := exists_affine_formula q
  let V := scaledPullbackEquiv A b c hc
  have hV (f : Schwartz) (z : Plane) : V f z = planeAction q f z := by
    change (c • pullback A b f) z = planeAction q f z
    rw [smul_apply, smul_eq_mul, pullback_apply]
    exact hformula f z
  refine ⟨V, hV, ?_⟩
  -- The pointwise formula determines the Schwartz equivalence uniquely.
  intro W hW
  apply ContinuousLinearEquiv.ext
  funext f
  ext z
  exact (hW f z).trans (hV f z).symm

/-- The Schwartz automorphism with the pointwise action prescribed in S7. -/
def schwartzAction (q : Symmetry) : Schwartz ≃L[ℝ] Schwartz :=
  (exists_unique_schwartz_action q).exists.choose

/-- The chosen Schwartz action has the prescribed formula (S7). -/
theorem schwartzAction_apply (q : Symmetry) (f : Schwartz) (z : Plane) :
    schwartzAction q f z = planeAction q f z :=
  (exists_unique_schwartz_action q).exists.choose_spec f z

/-- The Schwartz and characterized L² actions agree on the same test (S7). -/
theorem schwartzAction_toLp (U : L2Actions) (q : Symmetry) (f : Schwartz) :
    (schwartzAction q f).toLp 2 volume = U.val q (f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(schwartzAction q f).coeFn_toLp 2 volume,
    U.property q (f.toLp 2 volume),
    planeAction_congr_ae q (f.coeFn_toLp 2 volume).symm] with z hV hU hf
  exact hV.trans ((schwartzAction_apply q f z).trans (hf.trans hU.symm))

/-- All normalized actions preserve the Schwartz L² norm (S7). -/
theorem norm_toLp_schwartzAction (q : Symmetry) (f : Schwartz) :
    ‖(schwartzAction q f).toLp 2 volume‖ = ‖f.toLp 2 volume‖ := by
  obtain ⟨U, hU, _⟩ := L2Actions.exists_unique
  rw [schwartzAction_toLp ⟨U, hU⟩ q f]
  exact (U q).norm_map _

private theorem second_lineDeriv_pullback (A : Plane ≃L[ℝ] Plane) (v : Plane)
    (c : ℝ) (hc : c * c = 1) (hv : A v = c • v) (f : Schwartz) :
    LineDeriv.lineDerivOp v (LineDeriv.lineDerivOp v (pullback A 0 f)) =
      pullback A 0 (LineDeriv.lineDerivOp v (LineDeriv.lineDerivOp v f)) := by
  -- Each reflection sign occurs twice in a second coordinate derivative.
  rw [lineDeriv_pullback, lineDeriv_pullback, hv,
    LineDeriv.lineDerivOp_left_smul, LineDeriv.lineDerivOp_left_smul,
    LineDeriv.lineDerivOp_smul, smul_smul, hc, one_smul]

private theorem oscillator_pullback_reflection (A : Plane ≃L[ℝ] Plane)
    (ct cx : ℝ) (hct : ct * ct = 1) (hcx : cx * cx = 1)
    (ht : A (1, 0) = ct • (1, 0)) (hx : A (0, 1) = cx • (0, 1))
    (hp : ∀ z : Plane, (A z).1 ^ 2 + (A z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2)
    (f : Schwartz) : oscillator (pullback A 0 f) = pullback A 0 (oscillator f) := by
  have htt : timeDeriv (timeDeriv (pullback A 0 f)) =
      pullback A 0 (timeDeriv (timeDeriv f)) :=
    second_lineDeriv_pullback A (1, 0) ct hct ht f
  have hxx : spaceDeriv (spaceDeriv (pullback A 0 f)) =
      pullback A 0 (spaceDeriv (spaceDeriv f)) :=
    second_lineDeriv_pullback A (0, 1) cx hcx hx f
  -- The potential is invariant, while the two second derivatives commute with reflection.
  simp only [oscillator, htt, hxx, map_add, map_sub, map_neg]
  congr 1
  ext z
  have hg : (fun z : Plane => z.1 ^ 2 + z.2 ^ 2).HasTemperateGrowth :=
    hasTemperateGrowth_quadraticPotential
  simp only [pullback_apply, add_zero, SchwartzMap.smulLeftCLM_apply_apply hg,
    smul_eq_mul, hp]

/-- Time reflection commutes with the oscillator in eq:norm2. -/
theorem oscillator_schwartzAction_timeReflection (f : Schwartz) :
    oscillator (schwartzAction .timeReflection f) =
      schwartzAction .timeReflection (oscillator f) := by
  let A := triangularEquiv (-1) 0 1 (by norm_num) one_ne_zero
  have hA (g : Schwartz) : schwartzAction .timeReflection g = pullback A 0 g := by
    ext z
    simp only [schwartzAction_apply, planeAction, pullback_apply, A,
      triangularEquiv_apply, neg_one_mul, zero_mul, one_mul, zero_add, add_zero]
  rw [hA, hA]
  apply oscillator_pullback_reflection A (-1) 1 (by norm_num) (by norm_num)
  · ext <;> norm_num [A, triangularEquiv_apply]
  · ext <;> norm_num [A, triangularEquiv_apply]
  · intro z
    simp only [A, triangularEquiv_apply, neg_one_mul, zero_mul, one_mul, zero_add, neg_sq]

/-- Space reflection commutes with the oscillator in eq:norm2. -/
theorem oscillator_schwartzAction_spaceReflection (f : Schwartz) :
    oscillator (schwartzAction .spaceReflection f) =
      schwartzAction .spaceReflection (oscillator f) := by
  let A := triangularEquiv 1 0 (-1) one_ne_zero (by norm_num)
  have hA (g : Schwartz) : schwartzAction .spaceReflection g = pullback A 0 g := by
    ext z
    simp only [schwartzAction_apply, planeAction, pullback_apply, A,
      triangularEquiv_apply, neg_one_mul, zero_mul, one_mul, zero_add, add_zero]
  rw [hA, hA]
  apply oscillator_pullback_reflection A 1 (-1) (by norm_num) (by norm_num)
  · ext <;> norm_num [A, triangularEquiv_apply]
  · ext <;> norm_num [A, triangularEquiv_apply]
  · intro z
    simp only [A, triangularEquiv_apply, neg_one_mul, zero_mul, one_mul, zero_add, neg_sq]

/-- Negation is scalar negation on Schwartz tests (S7). -/
theorem schwartzAction_negation (f : Schwartz) : schwartzAction .negation f = -f := by
  ext z
  exact schwartzAction_apply .negation f z

/-- The affine actions in S7 are Schwartz automorphisms bounded for eq:SobWe. -/
theorem exists_bounded_schwartz_action (q : Symmetry) :
    ∃ V : Schwartz ≃L[ℝ] Schwartz,
      (∀ (f : Schwartz) (z : Plane), V f z = planeAction q f z) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : Schwartz) (E E' : ℝ),
        HasWeightedSobolevNormSq f E → HasWeightedSobolevNormSq (V f) E' → E' ≤ C * E := by
  -- Each generator has an invertible affine argument and a nonzero amplitude.
  obtain ⟨A, b, c, hc, hformula⟩ := exists_affine_formula q
  have hV (f : Schwartz) : schwartzAction q f = c • pullback A b f := by
    ext z
    rw [schwartzAction_apply, smul_apply, smul_eq_mul, pullback_apply]
    exact (hformula f z).symm
  refine ⟨schwartzAction q, schwartzAction_apply q, ?_⟩
  -- Combine the finite chain-rule estimate with the transformed weight estimate.
  simpa only [hV] using exists_scaled_pullback_bound A b c hc

end HermiteSobolev
