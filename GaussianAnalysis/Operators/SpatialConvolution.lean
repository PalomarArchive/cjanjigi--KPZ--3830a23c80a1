module

public import GaussianAnalysis.Frozen.BI.A2SpatialConvolution.ConvolveCoordinateL2
public import GaussianAnalysis.Frozen.BI.A2SpatialConvolution.ConvolveSpatialL2

public import GaussianAnalysis.Operators.SpatialConvolutionAux
public import GaussianAnalysis.Operators.L2Integration
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Data.List.FinRange
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spatial convolution on real L² spaces

Spatial smoothing is a Bochner integral of translated L² vectors.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ]

namespace RealMollifier

variable (φ : RealMollifier)





/-- Each one-coordinate translation average is Bochner integrable on the
full parameter-product L² space; [BI-6.1]. -/
theorem convolveCoordinateL2_integrable_provider (n : ℕ) (ε : {a : ℝ // 0 < a}) (i : Fin n)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    Integrable (fun v : ℝ => φ.rescale ε v •
      productL2Translation μ n (Pi.single i v) f) := by
  -- The orbit is continuous and has constant norm, so the density dominates it.
  have hcont := (productL2Translation_properties_provider μ n f).2.1.comp (continuous_single i)
  exact (rescale_integrable φ ε).smul_bdd ‖f‖ hcont.aestronglyMeasurable
    (Eventually.of_forall fun v => le_of_eq ((productL2Translation μ n (Pi.single i v)).norm_map f))


/-- Smoothing in one spatial coordinate is linear and contracts the full
product L² norm, including any independent randomness; [BI-6.1]. -/
theorem convolveCoordinateL2_linear_contraction_provider (n : ℕ)
    (ε : {a : ℝ // 0 < a}) (i : Fin n) :
    (∀ f g, φ.convolveCoordinateL2 μ n ε i (f + g) =
      φ.convolveCoordinateL2 μ n ε i f + φ.convolveCoordinateL2 μ n ε i g) ∧
    (∀ (c : ℝ) f, φ.convolveCoordinateL2 μ n ε i (c • f) =
      c • φ.convolveCoordinateL2 μ n ε i f) ∧
    (∀ f, ‖φ.convolveCoordinateL2 μ n ε i f‖ ≤ ‖f‖) := by
  -- Integrability allows linearity of the Bochner integral.
  have hadd : ∀ f g, φ.convolveCoordinateL2 μ n ε i (f + g) =
      φ.convolveCoordinateL2 μ n ε i f + φ.convolveCoordinateL2 μ n ε i g := by
    intro f g
    simp only [convolveCoordinateL2, map_add, smul_add]
    exact integral_add (φ.convolveCoordinateL2_integrable_provider μ n ε i f)
      (φ.convolveCoordinateL2_integrable_provider μ n ε i g)
  have hsmul : ∀ (c : ℝ) f, φ.convolveCoordinateL2 μ n ε i (c • f) = c • φ.convolveCoordinateL2 μ n ε i f := by
    intro c f
    simp only [convolveCoordinateL2, map_smul, smul_comm (φ.rescale ε _) c]
    exact integral_smul c _
  -- Mass one and the isometry bound give contraction.
  have hnorm : ∀ f, ‖φ.convolveCoordinateL2 μ n ε i f‖ ≤ ‖f‖ := by
    intro f
    calc
      ‖φ.convolveCoordinateL2 μ n ε i f‖ ≤ ∫ v, ‖φ.rescale ε v • productL2Translation μ n (Pi.single i v) f‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ v, φ.rescale ε v * ‖f‖ := by
        congr 1
        funext v
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rescale_nonneg φ ε v),
          (productL2Translation μ n (Pi.single i v)).norm_map]
      _ = ‖f‖ := by rw [integral_mul_const, rescale_integral, one_mul]
  exact ⟨hadd, hsmul, hnorm⟩


/-- One-coordinate smoothing converges strongly to the identity on the
parameter-product L² space; [BI-6.1]. -/
theorem convolveCoordinateL2_tendsto_provider (n : ℕ) (i : Fin n)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    Tendsto (fun ε : {a : ℝ // 0 < a} => φ.convolveCoordinateL2 μ n ε i f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) := by
  let l := comap (Subtype.val : {a : ℝ // 0 < a} → ℝ) (𝓝[>] (0 : ℝ))
  have hε : Tendsto (fun ε : {a : ℝ // 0 < a} => (ε : ℝ)) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hcont := (productL2Translation_properties_provider μ n f).2.1.comp (continuous_single i)
  -- Rescaling fixes the density while the translations approach zero.
  have hchange (ε : {a : ℝ // 0 < a}) : φ.convolveCoordinateL2 μ n ε i f =
      ∫ w : ℝ, φ.toFun w • productL2Translation μ n (Pi.single i ((ε : ℝ) * w)) f := by
    let H := fun w : ℝ => φ.toFun w • productL2Translation μ n (Pi.single i ((ε : ℝ) * w)) f
    have heq : (fun v : ℝ => φ.rescale ε v • productL2Translation μ n (Pi.single i v) f) =
        fun v => (ε : ℝ)⁻¹ • H (v / (ε : ℝ)) := by
      funext v
      simp only [rescale, H, smul_smul, mul_div_cancel₀ _ ε.property.ne']
    rw [convolveCoordinateL2, heq, integral_smul, Measure.integral_comp_div,
      abs_of_pos ε.property, smul_smul, inv_mul_cancel₀ ε.property.ne', one_smul]
  -- Dominated convergence uses the fixed integrable density and isometry bound.
  have hlim : Tendsto (fun ε : {a : ℝ // 0 < a} =>
      ∫ w : ℝ, φ.toFun w • productL2Translation μ n (Pi.single i ((ε : ℝ) * w)) f) l
      (𝓝 (∫ w : ℝ, φ.toFun w • f)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖φ.toFun w‖ * ‖f‖)
    · exact Eventually.of_forall fun ε =>
        (φ.smooth.continuous.smul (hcont.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun w => by
        rw [norm_smul, (productL2Translation μ n (Pi.single i _)).norm_map]
    · exact φ.integrable.norm.mul_const _
    · exact Eventually.of_forall fun w => by
        have ht := (hcont.tendsto 0).comp (by simpa only [zero_mul] using hε.mul_const w)
        simpa only [Function.comp_apply, zero_mul, Pi.single_zero, (productL2Translation_properties_provider μ n f).2.2.1]
          using tendsto_const_nhds.smul ht
  have hfirst : Tendsto (fun ε : {a : ℝ // 0 < a} => φ.convolveCoordinateL2 μ n ε i f) l (𝓝 f) := by
    simpa only [hchange, integral_smul_const, φ.integral_eq_one, one_smul] using hlim
  exact hfirst

private theorem convolveCoordinateL2_dist_le (n : ℕ) (ε : {a : ℝ // 0 < a}) (i : Fin n)
    (f g : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    dist (φ.convolveCoordinateL2 μ n ε i f) (φ.convolveCoordinateL2 μ n ε i g) ≤ dist f g := by
  obtain ⟨hadd, hsmul, hnorm⟩ := φ.convolveCoordinateL2_linear_contraction_provider μ n ε i
  have hneg : φ.convolveCoordinateL2 μ n ε i (-g) = -φ.convolveCoordinateL2 μ n ε i g := by
    simpa only [neg_one_smul] using hsmul (-1) g
  have hsub : φ.convolveCoordinateL2 μ n ε i (f - g) =
      φ.convolveCoordinateL2 μ n ε i f - φ.convolveCoordinateL2 μ n ε i g := by
    rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]
  simpa only [dist_eq_norm, hsub] using hnorm (f - g)

private theorem convolveCoordinateL2_tendsto_input (n : ℕ) (i : Fin n)
    (F : {a : ℝ // 0 < a} → Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))))
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))))
    (hF : Tendsto F (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f)) :
    Tendsto (fun ε => φ.convolveCoordinateL2 μ n ε i (F ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) := by
  have hfixed := φ.convolveCoordinateL2_tendsto_provider μ n i f
  -- Split the error into the varying-input error and the fixed-vector error.
  have hdist (ε : {a : ℝ // 0 < a}) :
      dist (φ.convolveCoordinateL2 μ n ε i (F ε)) f ≤
        dist (F ε) f + dist (φ.convolveCoordinateL2 μ n ε i f) f :=
    (dist_triangle _ _ _).trans (add_le_add
      (φ.convolveCoordinateL2_dist_le μ n ε i (F ε) f) le_rfl)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hdist
    (by simpa only [add_zero] using
      (tendsto_iff_dist_tendsto_zero.mp hF).add (tendsto_iff_dist_tendsto_zero.mp hfixed))

/-- Smoothing all noise spatial coordinates is linear and is a contraction
of the joint L² norm; [BI-6.1]. -/
theorem convolveSpatialL2_linear_contraction_provider (n : ℕ) (ε : {a : ℝ // 0 < a}) :
    (∀ f g, φ.convolveSpatialL2 μ n ε (f + g) =
      φ.convolveSpatialL2 μ n ε f + φ.convolveSpatialL2 μ n ε g) ∧
    (∀ (c : ℝ) f, φ.convolveSpatialL2 μ n ε (c • f) =
      c • φ.convolveSpatialL2 μ n ε f) ∧
    (∀ f, ‖φ.convolveSpatialL2 μ n ε f‖ ≤ ‖f‖) := by

  -- Induction composes the linearity and contraction of each coordinate.
  have hlist (l : List (Fin n)) :
      (∀ f g, l.foldl (fun h i => φ.convolveCoordinateL2 μ n ε i h) (f + g) =
        l.foldl (fun h i => φ.convolveCoordinateL2 μ n ε i h) f +
          l.foldl (fun h i => φ.convolveCoordinateL2 μ n ε i h) g) ∧
      (∀ (c : ℝ) f, l.foldl (fun h i => φ.convolveCoordinateL2 μ n ε i h) (c • f) =
        c • l.foldl (fun h i => φ.convolveCoordinateL2 μ n ε i h) f) ∧
      (∀ f, ‖l.foldl (fun h i => φ.convolveCoordinateL2 μ n ε i h) f‖ ≤ ‖f‖) := by
    induction l with
    | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => le_rfl⟩
    | cons i l ih =>
      obtain ⟨hadd, hsmul, hnorm⟩ := φ.convolveCoordinateL2_linear_contraction_provider μ n ε i
      simp only [List.foldl_cons]
      exact ⟨fun f g => by rw [hadd, ih.1],
        fun c f => by rw [hsmul, ih.2.1],
        fun f => (ih.2.2 _).trans (hnorm f)⟩
  exact hlist (List.finRange n)

/-- Smoothing still converges when the L² kernel itself varies with the
scale. This is the contraction step for changing initial data; [BI-6.1]. -/
theorem convolveSpatialL2_tendsto_of_tendsto_provider (n : ℕ)
    (F : {a : ℝ // 0 < a} → Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))))
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))))
    (hF : Tendsto F (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f)) :
    Tendsto (fun ε : {a : ℝ // 0 < a} => φ.convolveSpatialL2 μ n ε (F ε))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) := by

  -- Pass through the finite list, using contraction at each changing input.
  have hlist (l : List (Fin n))
      (F : {a : ℝ // 0 < a} → Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))))
      (hF : Tendsto F (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f)) :
      Tendsto (fun ε => l.foldl (fun g i => φ.convolveCoordinateL2 μ n ε i g) (F ε))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) := by
    induction l generalizing F with
    | nil => exact hF
    | cons i l ih =>
      exact ih (fun ε => φ.convolveCoordinateL2 μ n ε i (F ε))
        (φ.convolveCoordinateL2_tendsto_input μ n i F f hF)
  exact hlist (List.finRange n) F hF

/-- All-coordinate smoothing is a strong approximate identity, including
order zero, on the joint parameter-product L² space; [BI-6.1]. -/
theorem convolveSpatialL2_tendsto_provider (n : ℕ)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    Tendsto (fun ε : {a : ℝ // 0 < a} => φ.convolveSpatialL2 μ n ε f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) := by

  -- The constant-input case of the finite-coordinate approximation.
  exact φ.convolveSpatialL2_tendsto_of_tendsto_provider μ n (fun _ => f) f tendsto_const_nhds

/-- The one-coordinate Bochner average is the usual spatial convolution on
almost every parameter section, with integrable scalar integrands; [BI-6.1]. -/
theorem convolveCoordinateL2_coeFn_provider (n : ℕ) (ε : {a : ℝ // 0 < a}) (i : Fin n)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    ∀ᵐ q : S × (Fin n → ℝ) ∂μ.prod volume,
      Integrable (fun v : ℝ => φ.rescale ε v *
        f (q.1, q.2 - Pi.single i v)) ∧
      φ.convolveCoordinateL2 μ n ε i f q =
        ∫ v : ℝ, φ.rescale ε v * f (q.1, q.2 - Pi.single i v) := by

  -- Joint measurability and the vector representative lemma give sectionwise convolution.
  have hmeas : StronglyMeasurable (fun q : ℝ × (S × (Fin n → ℝ)) =>
      φ.rescale ε q.1 * f (q.2.1, q.2.2 - Pi.single i q.1)) :=
    ((rescale_continuous φ ε).stronglyMeasurable.comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable f).comp_measurable
        (measurable_snd.fst.prodMk (measurable_snd.snd.sub
          ((continuous_single i).measurable.comp measurable_fst))))
  have hr (v : ℝ) :
      ((φ.rescale ε v • productL2Translation μ n (Pi.single i v) f :
        Lp ℝ 2 (μ.prod volume)) : S × (Fin n → ℝ) → ℝ)
        =ᵐ[μ.prod volume] fun q => φ.rescale ε v * f (q.1, q.2 - Pi.single i v) := by
    filter_upwards [Lp.coeFn_smul (φ.rescale ε v) (productL2Translation μ n (Pi.single i v) f),
      (productL2Translation_properties_provider μ n f).1 (Pi.single i v)] with q hq hτ
    simpa only [Pi.smul_apply, smul_eq_mul, hτ] using hq
  exact integral_l2_coeFn volume (μ.prod volume) _ _
    (φ.convolveCoordinateL2_integrable_provider μ n ε i f) hmeas hr

private def coordinateCLM (n : ℕ) (ε : {a : ℝ // 0 < a}) (i : Fin n) :
    Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))) →L[ℝ]
      Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))) :=
  LinearMap.mkContinuous
    { toFun := φ.convolveCoordinateL2 μ n ε i
      map_add' := (φ.convolveCoordinateL2_linear_contraction_provider μ n ε i).1
      map_smul' := (φ.convolveCoordinateL2_linear_contraction_provider μ n ε i).2.1 }
    1 (by
      intro f
      change ‖φ.convolveCoordinateL2 μ n ε i f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using
        (φ.convolveCoordinateL2_linear_contraction_provider μ n ε i).2.2 f)

private theorem translation_convolveCoordinate (n : ℕ) (ε : {a : ℝ // 0 < a}) (i : Fin n)
    (v : Fin n → ℝ) (hcomm : ∀ w : ℝ, v + Pi.single i w = Pi.single i w + v)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    productL2Translation μ n v (φ.convolveCoordinateL2 μ n ε i f) =
      φ.convolveCoordinateL2 μ n ε i (productL2Translation μ n v f) := by
  -- Translation passes through the Bochner average and commutes with its orbit.
  change (productL2Translation μ n v).toContinuousLinearMap
    (∫ w : ℝ, φ.rescale ε w • productL2Translation μ n (Pi.single i w) f) = _
  rw [← ContinuousLinearMap.integral_comp_comm _
    (φ.convolveCoordinateL2_integrable_provider μ n ε i f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    change productL2Translation μ n v
      (φ.rescale ε w • productL2Translation μ n (Pi.single i w) f) =
      φ.rescale ε w • productL2Translation μ n (Pi.single i w) (productL2Translation μ n v f)
    rw [map_smul, (productL2Translation_properties_provider μ n f).2.2.2,
      hcomm w, ← (productL2Translation_properties_provider μ n f).2.2.2]

/-- Smoothings in distinct spatial coordinates commute, even with different
positive scales; [BI-6.1]. -/
theorem convolveCoordinateL2_comm_provider (n : ℕ)
    (ε δ : {a : ℝ // 0 < a}) (i j : Fin n) (hij : i ≠ j)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    φ.convolveCoordinateL2 μ n ε i (φ.convolveCoordinateL2 μ n δ j f) =
      φ.convolveCoordinateL2 μ n δ j (φ.convolveCoordinateL2 μ n ε i f) := by

  -- Commute the two averages using bounded linearity and commuting translations.
  change coordinateCLM μ φ n ε i
    (∫ w : ℝ, φ.rescale δ w • productL2Translation μ n (Pi.single j w) f) = _
  rw [← ContinuousLinearMap.integral_comp_comm _
    (φ.convolveCoordinateL2_integrable_provider μ n δ j f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    change coordinateCLM μ φ n ε i
      (φ.rescale δ w • productL2Translation μ n (Pi.single j w) f) = _
    rw [map_smul]
    change φ.rescale δ w • φ.convolveCoordinateL2 μ n ε i
      (productL2Translation μ n (Pi.single j w) f) =
      φ.rescale δ w • productL2Translation μ n (Pi.single j w) (φ.convolveCoordinateL2 μ n ε i f)
    have hcomm (t : ℝ) : (Pi.single j w : Fin n → ℝ) + Pi.single i t = Pi.single i t + Pi.single j w := by
      ext k
      by_cases hk : k = i
      · subst k
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, zero_add, add_zero]
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hk, zero_add, add_zero]
    rw [φ.translation_convolveCoordinate μ n ε i (Pi.single j w) hcomm]

/-- Two successive smoothings give convolution by `Rε = φε ⋆ φε`, with
absolutely integrable scalar integrands; [BI-6.2]. -/
theorem convolveL2_covariance_coeFn_provider (ε : {a : ℝ // 0 < a})
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ConvolutionExists (φ.rescale ε) (φ.rescale ε)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
    (∀ x : ℝ, Integrable (fun v : ℝ => φ.covariance ε v * f (x - v))) ∧
    (φ.convolveL2 ε (φ.convolveL2 ε f) : ℝ → ℝ) =ᵐ[volume]
      (φ.covariance ε ⋆ (f : ℝ → ℝ)) := by

  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hc := φ.rescale_compactSupport ε
  have hcont := φ.rescale_continuous ε
  have hint := φ.rescale_integrable ε
  have hf := (Lp.memLp f).norm.locallyIntegrable (by norm_num)
  -- The autocorrelation is continuous with compact support, so Hölder applies again.
  have hex : ConvolutionExists (φ.rescale ε) (φ.rescale ε) L volume :=
    hc.convolutionExists_left L hcont hint.locallyIntegrable
  have hcovcont : Continuous (φ.covariance ε) :=
    hc.continuous_convolution_left L hcont hint.locallyIntegrable
  have hcovcompact : HasCompactSupport (φ.covariance ε) := hc.convolution L hc
  have hcovex := ConvolutionExists.of_memLp_memLp (L := L)
    (hcovcont.memLp_of_hasCompactSupport (p := 2) hcovcompact) (Lp.memLp f)
  refine ⟨hex, hcovex, ?_⟩
  -- Absolute-integrability hypotheses justify associativity of scalar convolution.
  have hnormcont : Continuous ((fun x => ‖φ.rescale ε x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
      (fun x => ‖f x‖)) :=
    hc.norm.continuous_convolution_left _ hcont.norm hf
  have hassoc (x : ℝ) : (φ.covariance ε ⋆ (f : ℝ → ℝ)) x =
      (φ.rescale ε ⋆ (φ.rescale ε ⋆ (f : ℝ → ℝ))) x :=
    convolution_assoc L L L L (fun a b c => mul_assoc a b c)
      hcont.aestronglyMeasurable hcont.aestronglyMeasurable (Lp.aestronglyMeasurable f)
      (Eventually.of_forall hex)
      (Eventually.of_forall (hc.norm.convolutionExists_left _ hcont.norm hf))
      (hc.norm.convolutionExists_left _ hcont.norm hnormcont.locallyIntegrable x)
  have hcongr := convolution_congr L (EventuallyEq.rfl : φ.rescale ε =ᵐ[volume] φ.rescale ε)
    (φ.convolveL2_coeFn_provider ε f).2
  have hout := (φ.convolveL2_coeFn_provider ε (φ.convolveL2 ε f)).2
  rw [hcongr] at hout
  exact hout.trans (Eventually.of_forall fun x => (hassoc x).symm)

/-- The finite product of coordinate smoothings is the Bochner average with
product mollifier density; the vector and scalar integrals are integrable.
This includes the empty product at order zero; [BI-6.1]. -/
theorem convolveSpatialL2_integral_provider (n : ℕ) (ε : {a : ℝ // 0 < a})
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    Integrable (fun v : Fin n → ℝ =>
      (∏ i, φ.rescale ε (v i)) • productL2Translation μ n v f) ∧
    φ.convolveSpatialL2 μ n ε f =
      (∫ v : Fin n → ℝ, (∏ i, φ.rescale ε (v i)) •
        productL2Translation μ n v f) ∧
    (∀ᵐ q : S × (Fin n → ℝ) ∂μ.prod volume,
      Integrable (fun v : Fin n → ℝ =>
        (∏ i, φ.rescale ε (v i)) * f (q.1, q.2 - v)) ∧
      φ.convolveSpatialL2 μ n ε f q =
        ∫ v : Fin n → ℝ, (∏ i, φ.rescale ε (v i)) * f (q.1, q.2 - v)) := by

  let E := Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))
  let B := fun (m : ℕ) (ι : Fin m → Fin n) (g : E) (v : Fin m → ℝ) =>
    (∏ k, φ.rescale ε (v k)) • productL2Translation μ n (∑ k, Pi.single (ι k) (v k)) g
  -- Every partial product average is integrable, by mass-one density and isometry.
  have hsum (m : ℕ) (ι : Fin m → Fin n) :
      Continuous (fun v : Fin m → ℝ => ∑ k, (Pi.single (ι k) (v k) : Fin n → ℝ)) :=
    continuous_finsetSum _ fun k _ =>
      (continuous_single (A := fun _ : Fin n => ℝ) (ι k) : Continuous (fun x : ℝ => (Pi.single (ι k) x : Fin n → ℝ))).comp
        (continuous_apply k)
  have hBint (m : ℕ) (ι : Fin m → Fin n) (g : E) : Integrable (B m ι g) := by
    have hd : Integrable (fun v : Fin m → ℝ => ∏ k, φ.rescale ε (v k)) :=
      Integrable.fintype_prod (fun _ => φ.rescale_integrable ε)
    exact hd.smul_bdd ‖g‖
      (((productL2Translation_properties_provider μ n g).2.1.comp (hsum m ι)).aestronglyMeasurable)
      (Eventually.of_forall fun v => le_of_eq ((productL2Translation μ n _).norm_map g))
  -- Package a finite sequence as a bounded linear map to exchange it with an integral.
  let D : List (Fin n) → E →L[ℝ] E := fun l =>
    l.foldr (fun i L => L.comp (coordinateCLM μ φ n ε i)) (ContinuousLinearMap.id ℝ E)
  have hD (l : List (Fin n)) (g : E) : D l g =
      l.foldl (fun h i => φ.convolveCoordinateL2 μ n ε i h) g := by
    induction l generalizing g with
    | nil => rfl
    | cons i l ih =>
      change D l (φ.convolveCoordinateL2 μ n ε i g) = _
      exact ih _
  have hBsucc (m : ℕ) (ι : Fin (m + 1) → Fin n) (g : E) (a : ℝ) (u : Fin m → ℝ) :
      B (m + 1) ι g (Fin.cons a u) =
        φ.rescale ε a • B m (fun k => ι k.succ)
          (productL2Translation μ n (Pi.single (ι 0) a) g) u := by
    dsimp only [B]
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [(productL2Translation_properties_provider μ n g).2.2.2, smul_smul]
    rw [add_comm (Pi.single (ι 0) a : Fin n → ℝ)
      (∑ k : Fin m, Pi.single (ι k.succ) (u k))]
  have hfold (m : ℕ) (ι : Fin m → Fin n) (g : E) :
      (List.finRange m).foldl (fun h k => φ.convolveCoordinateL2 μ n ε (ι k) h) g =
        ∫ v, B m ι g v := by
    induction m generalizing g with
    | zero =>
      simp only [B, List.finRange_zero, List.foldl_nil, Finset.univ_eq_empty,
        Finset.prod_empty, Finset.sum_empty, one_smul,
        (productL2Translation_properties_provider μ n g).2.2.1]
      rw [integral_unique]
      change g = ((Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) univ).toReal • g
      rw [Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]
    | succ m ih =>
      rw [List.finRange_succ, List.foldl_cons, List.foldl_map, ih]
      symm
      rw [integral_piFin_cons m _ (hBint (m + 1) ι g)]
      let l := (List.finRange m).map (fun k => ι k.succ)
      have hstep (a : ℝ) : (∫ u : Fin m → ℝ, B (m + 1) ι g (Fin.cons a u)) =
          D l (φ.rescale ε a • productL2Translation μ n (Pi.single (ι 0) a) g) := by
        simp_rw [hBsucc, integral_smul, ← ih]
        rw [map_smul, hD, List.foldl_map]
      calc
        _ = ∫ a : ℝ, D l (φ.rescale ε a • productL2Translation μ n (Pi.single (ι 0) a) g) :=
          integral_congr_ae (Eventually.of_forall hstep)
        _ = D l (φ.convolveCoordinateL2 μ n ε (ι 0) g) :=
          (D l).integral_comp_comm (φ.convolveCoordinateL2_integrable_provider μ n ε (ι 0) g)
        _ = ∫ u, B m (fun k => ι k.succ) (φ.convolveCoordinateL2 μ n ε (ι 0) g) u := by
          rw [hD, List.foldl_map, ih]
  have hcanonical : B n id f = fun v : Fin n → ℝ =>
      (∏ i, φ.rescale ε (v i)) • productL2Translation μ n v f := by
    funext v
    simp only [B, id_eq, Finset.univ_sum_single]
  have hint : Integrable (fun v : Fin n → ℝ =>
      (∏ i, φ.rescale ε (v i)) • productL2Translation μ n v f) := by
    rw [← hcanonical]
    exact hBint n id f
  have hvec : φ.convolveSpatialL2 μ n ε f =
      ∫ v : Fin n → ℝ, (∏ i, φ.rescale ε (v i)) • productL2Translation μ n v f := by
    simpa only [convolveSpatialL2, id_eq, hcanonical] using hfold n id f
  refine ⟨hint, hvec, ?_⟩
  -- Apply the representative lemma to the integrable product average.
  have hd : Continuous (fun v : Fin n → ℝ => ∏ i, φ.rescale ε (v i)) :=
    continuous_finsetProd _ fun i _ => (φ.rescale_continuous ε).comp (continuous_apply i)
  have hmeas : StronglyMeasurable (fun q : (Fin n → ℝ) × (S × (Fin n → ℝ)) =>
      (∏ i, φ.rescale ε (q.1 i)) * f (q.2.1, q.2.2 - q.1)) :=
    (hd.stronglyMeasurable.comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable f).comp_measurable
        (measurable_snd.fst.prodMk (measurable_snd.snd.sub measurable_fst)))
  have hr (v : Fin n → ℝ) :
      (((∏ i, φ.rescale ε (v i)) • productL2Translation μ n v f : E) : S × (Fin n → ℝ) → ℝ)
        =ᵐ[μ.prod volume] fun q => (∏ i, φ.rescale ε (v i)) * f (q.1, q.2 - v) := by
    filter_upwards [Lp.coeFn_smul (∏ i, φ.rescale ε (v i)) (productL2Translation μ n v f),
      (productL2Translation_properties_provider μ n f).1 v] with q hq hτ
    simpa only [Pi.smul_apply, smul_eq_mul, hτ] using hq
  rw [hvec]
  exact integral_l2_coeFn volume (μ.prod volume) _ _ hint hmeas hr

end RealMollifier
end GaussianAnalysis
