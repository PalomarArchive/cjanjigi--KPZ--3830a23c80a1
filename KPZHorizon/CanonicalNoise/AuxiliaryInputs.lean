module

public import KPZHorizon.CanonicalNoise.BrownianVersions
public import KPZHorizon.FiniteLawAux

@[expose] public section

/-! # Horizon inputs on the auxiliary Brownian law

G9 H13 constructs the finite drifted input and its independent driving paths
from disjoint coordinates of the prescribed auxiliary law.
-/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace KPZHorizon

/-- G9 H13: coordinate zero drives the horizon inputs, independently of the
finite family formed from the positive coordinates. -/
theorem exists_auxiliary_horizon_inputs
    (Q : Measure (ℕ → C(ℝ, ℝ))) [IsProbabilityMeasure Q]
    (hInd : iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q)
    (hBrownian : ∀ n : ℕ, PathLaws.IsTwoSidedBrownianReal
      (fun b : ℕ → C(ℝ, ℝ) => b n) Q)
    (n : ℕ) (lam : KPZHorizon.OrderedDrifts n) (a : ℝ) :
    ∃ (B : (ℕ → C(ℝ, ℝ)) → PathLaws.Queues.PinnedPath)
      (Y : (ℕ → C(ℝ, ℝ)) → Fin n → PathLaws.Queues.PinnedPath)
      (D : (ℕ → C(ℝ, ℝ)) → KPZHorizon.ZeroSlopeDriver),
      Measurable B ∧ Measurable Y ∧ Measurable D ∧
      PathLaws.is_two_sided_brownian_with_drift
        (fun b => (B b).1) Q 1 a ∧
      KPZHorizon.is_nu lam (Measure.map Y Q) ∧
      HasLaw Y (Measure.map Y Q) Q ∧
      IndepFun B Y Q ∧
      PathLaws.IsTwoSidedBrownianReal (fun b => (D b).1.1) Q ∧
      IndepFun D Y Q ∧
      KPZHorizon.is_standard_driver_law (Measure.map D Q) := by
  classical
  -- Choose the coordinatewise measurable versions, adding the prescribed drifts.
  obtain ⟨b0, d0, mb0, md0, hb0, hd0⟩ :=
    exists_auxiliary_brownian_versions Q hBrownian 0 a
  have hv (i : Fin n) := exists_auxiliary_brownian_versions Q hBrownian
    (i.val + 1) (lam.1 i)
  choose p d mp md hp hd using hv
  let B := fun b : ℕ → C(ℝ, ℝ) => b0 (b 0)
  let Y := fun b : ℕ → C(ℝ, ℝ) => fun i : Fin n => p i (b (i.val + 1))
  let D := fun b : ℕ → C(ℝ, ℝ) => d0 (b 0)
  have mB : Measurable B := mb0.comp (measurable_pi_apply 0)
  have mY : Measurable Y := Measurable.of_eval fun i =>
    (mp i).comp (measurable_pi_apply (i.val + 1))
  have mD : Measurable D := md0.comp (measurable_pi_apply 0)
  have drift (j : ℕ) (c : ℝ) (f : C(ℝ, ℝ) → PinnedPath)
      (hf : (fun b : ℕ → C(ℝ, ℝ) => (f (b j)).1) =ᵐ[Q]
        fun b => affineBrownianPath 1 c (b j)) :
      is_two_sided_brownian_with_drift (fun b => (f (b j)).1) Q 1 c := by
    have ha := is_two_sided_brownian_with_drift_affine_provider Q _
      (hBrownian j) 1 c one_ne_zero
    have ha' : is_two_sided_brownian_with_drift
        (fun b => affineBrownianPath 1 c (b j)) Q 1 c := by
      simpa only [one_pow] using ha
    exact brownian_drift_of_identDistrib ha' (IdentDistrib.of_ae_eq
      (is_two_sided_brownian_with_drift_aemeasurable_zero_provider Q _ _ _ ha').1 hf.symm)
  have hB := drift 0 a b0 hb0
  have hY (i : Fin n) := drift (i.val + 1) (lam.1 i) (p i) (hp i)
  have hD : IsTwoSidedBrownianReal (fun b => (D b).1.1) Q :=
    (hBrownian 0).congr_paths hd0.symm
  -- Distinct positive coordinates remain independent under measurable maps.
  have hinj : Function.Injective (fun i : Fin n => i.val + 1) := by
    intro i j hij
    change i.val + 1 = j.val + 1 at hij
    apply Fin.ext
    omega
  have hiY : iIndepFun (fun i b => (Y b i).1) Q :=
    (hInd.precomp hinj).comp (fun i => fun w => (p i w).1)
      (fun i => measurable_subtype_coe.comp (mp i))
  have hnu : is_nu lam (Q.map Y) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff mY.aemeasurable).mpr inferInstance,
      (indep_map_iff Q Y mY _ (fun i =>
        measurable_subtype_coe.comp (measurable_pi_apply i))).mpr hiY, ?_⟩
    intro i
    exact (brownian_map_iff Q Y mY _
      (measurable_subtype_coe.comp (measurable_pi_apply i)) 1 (lam.1 i)).mpr (hY i)
  -- Separate coordinate zero from the positive finite block before transforming.
  let S : Finset ℕ := {0}
  let T : Finset ℕ := Finset.univ.image (fun i : Fin n => i.val + 1)
  have hST : Disjoint S T := by
    simp only [S, T, Finset.disjoint_singleton_left, Finset.mem_image,
      Finset.mem_univ, true_and, not_exists]
    intro i
    omega
  have hi := hInd.indepFun_finset S T hST (fun j => measurable_pi_apply j)
  let z : (S → C(ℝ, ℝ)) → C(ℝ, ℝ) := fun w => w ⟨0, by simp [S]⟩
  let ys : (T → C(ℝ, ℝ)) → Fin n → PinnedPath := fun w i =>
    p i (w ⟨i.val + 1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  have mz : Measurable z := measurable_pi_apply _
  have mys : Measurable ys := Measurable.of_eval fun i =>
    (mp i).comp (measurable_pi_apply _)
  have hBY : IndepFun B Y Q := hi.comp (mb0.comp mz) mys
  have hDY : IndepFun D Y Q := hi.comp (md0.comp mz) mys
  -- Pushforward gives the actual finite input law and standard driver law.
  have hid : IdentDistrib (fun b => (D b).1.1)
      (fun d : ZeroSlopeDriver => d.1.1) Q (Q.map D) :=
    ⟨(measurable_subtype_coe.comp (measurable_subtype_coe.comp mD)).aemeasurable,
      (measurable_subtype_coe.comp measurable_subtype_coe).aemeasurable,
      (Measure.map_map (measurable_subtype_coe.comp measurable_subtype_coe) mD).symm⟩
  exact ⟨B, Y, D, mB, mY, mD, hB, hnu, hasLaw_map mY.aemeasurable,
    hBY, hD, hDY, (Measure.isProbabilityMeasure_map_iff mD.aemeasurable).mpr inferInstance,
    hD.of_identDistrib hid⟩

end KPZHorizon
