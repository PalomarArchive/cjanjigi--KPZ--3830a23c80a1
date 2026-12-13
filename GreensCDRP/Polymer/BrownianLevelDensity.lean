module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Brownian grid level densities

The finite-dimensional calculation used in `lem:BBest` changes independent
Gaussian increments into levels by a triangular map of determinant one.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private def levelDiff (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun a i := (Fin.cons 0 a : Fin (n + 2) → ℝ) i.succ -
    (Fin.cons 0 a : Fin (n + 2) → ℝ) i.castSucc
  map_add' a b := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.castSucc_succ, Fin.cons_succ, Pi.add_apply]
      ring
  map_smul' c a := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.castSucc_succ, Fin.cons_succ, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      ring

private theorem levelDiff_det (n : ℕ) : (levelDiff n).det = 1 := by
  classical
  rw [← LinearMap.det_toMatrix' (levelDiff n)]
  have htri : (LinearMap.toMatrix' (levelDiff n)).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    rw [LinearMap.toMatrix'_apply]
    change (Fin.cons 0 (Pi.single j 1) : Fin (n + 2) → ℝ) i.succ -
      (Fin.cons 0 (Pi.single j 1) : Fin (n + 2) → ℝ) i.castSucc = 0
    cases i using Fin.cases with
    | zero => simp [ne_of_lt hij]
    | succ l =>
      simp only [Fin.castSucc_succ, Fin.cons_succ]
      have h₁ : l.succ ≠ j := ne_of_lt hij
      have h₂ : l.castSucc ≠ j := ne_of_lt (lt_trans Fin.castSucc_lt_succ hij)
      simp [h₁, h₂]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  rw [LinearMap.toMatrix'_apply]
  change (Fin.cons 0 (Pi.single i 1) : Fin (n + 2) → ℝ) i.succ -
    (Fin.cons 0 (Pi.single i 1) : Fin (n + 2) → ℝ) i.castSucc = 1
  refine Fin.cases ?_ (fun l => ?_) i
  · simp
  · simp [Fin.castSucc_succ, ne_of_lt Fin.castSucc_lt_succ]

private noncomputable def levelDiffEquiv (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  ((levelDiff n).equivOfIsUnitDet (by rw [levelDiff_det]; exact isUnit_one)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem levelDiffEquiv_apply (n : ℕ) (a : Fin (n + 1) → ℝ) :
    levelDiffEquiv n a = levelDiff n a := by
  change ((levelDiff n).equivOfIsUnitDet
    (by rw [levelDiff_det]; exact isUnit_one)) a = levelDiff n a
  exact LinearMap.equivOfIsUnitDet_apply _ a

private theorem levelDiff_preserving (n : ℕ) :
    MeasurePreserving (levelDiffEquiv n) volume volume := by
  refine ⟨(levelDiffEquiv n).measurable, ?_⟩
  have heq : (levelDiffEquiv n : _ → _) = levelDiff n :=
    funext (levelDiffEquiv_apply n)
  rw [heq, Real.map_linearMap_volume_pi_eq_smul_volume_pi]
  · simp only [levelDiff_det, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  · rw [levelDiff_det]
    exact one_ne_zero

private theorem pi_gaussian_density {ι : Type*} [Fintype ι] (v : ι → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i => gaussianReal 0 (v i)) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun a => ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (a i))) := by
  classical
  -- Check rectangles by finite-product integration of the scalar densities.
  refine Measure.pi_eq (μ := fun i => gaussianReal 0 (v i)) (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hint i : Integrable (gaussianPDFReal 0 (v i)) (volume.restrict (s i)) :=
    (integrable_gaussianPDFReal 0 (v i)).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
    (ae_of_all _ (fun a => Finset.prod_nonneg
      (fun i _ => gaussianPDFReal_nonneg 0 (v i) (a i)))),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 (v i)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_of_var_ne_zero 0 (hv i), withDensity_apply _ (hs i), gaussianPDF_def]
  exact ofReal_integral_eq_lintegral_ofReal (hint i)
    (ae_of_all _ (gaussianPDFReal_nonneg 0 (v i)))

private theorem map_density_comp {ι : Type*} [Fintype ι]
    (e : (ι → ℝ) ≃ᵐ (ι → ℝ)) (he : MeasurePreserving e volume volume)
    (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ((volume : Measure (ι → ℝ)).withDensity (fun a => f (e a))).map e =
      volume.withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  exact he.setLIntegral_comp_preimage hs hf

/-- The Brownian levels on a grid starting at zero, translated by `y`, have the
product of successive heat densities. This is the finite-dimensional input to
the affine bridge representation in `lem:BBest`. -/
theorem brownian_grid_level_density :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ {k : ℕ} (τ : Fin (k + 2) → ℝ≥0), StrictMono τ → τ 0 = 0 →
      ∀ y : ℝ,
        (W : Measure C(ℝ≥0, ℝ)).map (fun w (i : Fin (k + 1)) => y + w (τ i.succ)) =
          (volume : Measure (Fin (k + 1) → ℝ)).withDensity
            (fun a => ENNReal.ofReal (∏ i : Fin (k + 1),
              heat ((τ i.succ : ℝ) - (τ i.castSucc : ℝ))
                ((Fin.cons y a : Fin (k + 2) → ℝ) i.succ -
                  (Fin.cons y a : Fin (k + 2) → ℝ) i.castSucc))) := by
  intro W hW k τ hτ hτ0 y
  have hd (i : Fin (k + 1)) : 0 < (τ i.succ : ℝ) - (τ i.castSucc : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (hτ Fin.castSucc_lt_succ))
  let v (i : Fin (k + 1)) : ℝ≥0 := ⟨(τ i.succ : ℝ) - (τ i.castSucc : ℝ), (hd i).le⟩
  have hv (i : Fin (k + 1)) : v i ≠ 0 := by
    exact ne_of_gt (show 0 < v i from hd i)
  -- Independent increments give the product Gaussian law.
  have hscalar (i : Fin (k + 1)) :
      HasLaw (fun w : C(ℝ≥0, ℝ) => w (τ i.succ) - w (τ i.castSucc))
        (gaussianReal 0 (v i)) (W : Measure C(ℝ≥0, ℝ)) := by
    have hdist : nndist (τ i.succ : ℝ) (τ i.castSucc : ℝ) = v i := by
      apply NNReal.eq
      exact abs_of_pos (hd i)
    rw [← hdist]
    exact hW.hasLaw_sub (τ i.succ) (τ i.castSucc)
  have hinc := ((hW.hasIndepIncrements (k + 1) τ hτ.monotone).hasLaw_pi hscalar).map_eq
  -- Subtract the initial height, then take successive differences.
  let e : (Fin (k + 1) → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
    (MeasurableEquiv.addRight (fun _ : Fin (k + 1) => -y)).trans (levelDiffEquiv k)
  have he : MeasurePreserving e volume volume :=
    (levelDiff_preserving k).comp
      (measurePreserving_add_right volume (fun _ : Fin (k + 1) => -y))
  have he_apply (a : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
      e a i = (Fin.cons y a : Fin (k + 2) → ℝ) i.succ -
        (Fin.cons y a : Fin (k + 2) → ℝ) i.castSucc := by
    change levelDiffEquiv k (a + (fun _ => -y)) i = _
    rw [levelDiffEquiv_apply]
    change (Fin.cons 0 (a + (fun _ => -y)) : Fin (k + 2) → ℝ) i.succ -
      (Fin.cons 0 (a + (fun _ => -y)) : Fin (k + 2) → ℝ) i.castSucc = _
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sub_eq_add_neg]
    · simp only [Fin.castSucc_succ, Fin.cons_succ, Pi.add_apply]
      ring
  let f (a : Fin (k + 1) → ℝ) := ENNReal.ofReal (∏ i, gaussianPDFReal 0 (v i) (a i))
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  -- The determinant-one map pulls the product density back to the heat product.
  have hpdf : (fun a => f (e a)) =
      (fun a => ENNReal.ofReal (∏ i : Fin (k + 1),
        heat ((τ i.succ : ℝ) - (τ i.castSucc : ℝ))
          ((Fin.cons y a : Fin (k + 2) → ℝ) i.succ -
            (Fin.cons y a : Fin (k + 2) → ℝ) i.castSucc))) := by
    funext a
    dsimp only [f]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [he_apply]
    exact (heat_eq_centered_gaussianPDFReal (hd i) _).symm
  have htransform := map_density_comp e he f hf
  rw [hpdf] at htransform
  -- The coordinate differences agree almost surely, using the Brownian start at zero.
  apply e.map_measurableEquiv_injective
  have hlevels : Measurable (fun w : C(ℝ≥0, ℝ) =>
      fun i : Fin (k + 1) => y + w (τ i.succ)) :=
    Measurable.of_eval (fun i => measurable_const.add
      (ContinuousMap.measurable_eval (τ i.succ)))
  rw [htransform, Measure.map_map e.measurable hlevels]
  calc
    (W : Measure C(ℝ≥0, ℝ)).map
        (e ∘ (fun w (i : Fin (k + 1)) => y + w (τ i.succ))) =
        (W : Measure C(ℝ≥0, ℝ)).map
          (fun w (i : Fin (k + 1)) => w (τ i.succ) - w (τ i.castSucc)) := by
      apply Measure.map_congr
      filter_upwards [hW.eval_zero_ae_eq_zero] with w hw
      ext i
      rw [Function.comp_apply, he_apply]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hτ0, hw]
      · simp only [Fin.castSucc_succ, Fin.cons_succ]
        ring
    _ = Measure.pi (fun i => gaussianReal 0 (v i)) := hinc
    _ = (volume : Measure (Fin (k + 1) → ℝ)).withDensity f := pi_gaussian_density v hv

end GreensCDRP

end
