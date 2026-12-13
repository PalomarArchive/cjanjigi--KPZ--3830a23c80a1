module

public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Gaussian.Evaluations
public import HermiteSobolev.Gaussian.ScalarSeries
public import HermiteSobolev.Space.Inclusion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Sequences

/-! # Extension of canonical evaluations

The variance isometry extends the canonical evaluations from the dense inclusion
range to all plane `L²`. Gaussian closure gives the finite Gaussian laws, and
representatives retain pointwise agreement with dual evaluation on the inclusion range.
This supplies the extension in `sec:WNsetting`.
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- Canonical evaluation extends to white noise on plane `L²`, agreeing with
dual evaluation at every dual point for Sobolev tests (`sec:WNsetting`). -/
theorem CanonicalMeasure.exists_white_noise_extension (ι : Inclusion) (μ : CanonicalMeasure ι) :
    ∃ W : L2 → HDual → ℝ, IsWhiteNoise μ.val W ∧
      ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ := by
  classical
  have : IsProbabilityMeasure μ.val := μ.property.1
  obtain ⟨_, hinj, hdense⟩ := Inclusion.continuous_injective_denseRange ι
  obtain ⟨hprocess, hmom, hcov⟩ := CanonicalMeasure.evaluation_laws ι μ
  -- Regard evaluation as a linear map into scalar `L²(μ)`.
  let E : H →ₗ[ℝ] Lp ℝ 2 μ.val :=
    { toFun := fun f => (hmom f).1.toLp (evaluation f)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hmom (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((hmom f).1.toLp _) ((hmom g).1.toLp _),
          (hmom f).1.coeFn_toLp, (hmom g).1.coeFn_toLp] with φ hfg hadd hf hg
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        exact φ.map_add f g
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [(hmom (a • f)).1.coeFn_toLp,
          Lp.coeFn_smul a ((hmom f).1.toLp _), (hmom f).1.coeFn_toLp] with φ haf hs hf
        change ((hmom (a • f)).1.toLp _) φ = (a • (hmom f).1.toLp _) φ
        rw [haf, hs, Pi.smul_apply, hf]
        exact φ.map_smul a f }
  have hE (f : H) : (E f : HDual → ℝ) =ᵐ[μ.val] evaluation f :=
    (hmom f).1.coeFn_toLp
  -- The covariance identity is the variance isometry.
  have hinner (f g : H) : inner ℝ (E f) (E g) = inner ℝ (ι.val f) (ι.val g) := by
    rw [MeasureTheory.L2.inner_def]
    have he : (fun φ => inner ℝ (E f φ) (E g φ)) =ᵐ[μ.val]
        fun φ => evaluation f φ * evaluation g φ := by
      filter_upwards [hE f, hE g] with φ hf hg
      simp only [Real.inner_apply, hf, hg]
    exact (integral_congr_ae he).trans (hcov f g).2
  have hnorm (f : H) : ‖E f‖ = ‖ι.val f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using hinner f f
  let T : L2 →ₗᵢ[ℝ] Lp ℝ 2 μ.val := E.extendOfIsometry hdense hnorm
  have hT (f : H) : T (ι.val f) = E f :=
    E.extendOfIsometry_eq hdense hnorm f
  -- Gaussian closure along dense test approximations gives every scalar law.
  have hgauss (f : L2) : HasGaussianLaw (T f : HDual → ℝ) μ.val := by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense f)
    choose v hv using hu
    apply hasGaussianLaw_of_tendsto_L2 μ.val (fun n => T (u n)) (T f)
    · intro n
      rw [← hv n, hT]
      exact (hprocess.hasGaussianLaw_eval (v n)).congr (hE (v n)).symm
    · exact T.continuous.continuousAt.tendsto.comp hlim
  -- Every finite linear combination is the corresponding single extended test.
  have hsum (I : Finset L2) (c : I → ℝ) :
      (T (∑ i : I, c i • (i : L2)) : HDual → ℝ) =ᵐ[μ.val]
        fun φ => ∑ i : I, c i * T (i : L2) φ := by
    simp only [map_sum, map_smul]
    have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun i : I => c i • T (i : L2))
    have hsm : ∀ᵐ φ ∂μ.val, ∀ i : I,
        (c i • T (i : L2)) φ = c i * T (i : L2) φ :=
      ae_all_iff.2 (fun i => Lp.coeFn_smul (c i) (T (i : L2)))
    filter_upwards [hs, hsm] with φ hφ hi
    exact hφ.trans (Finset.sum_congr rfl (fun i _ => hi i))
  have hjoint : IsGaussianProcess (fun f => (T f : HDual → ℝ)) μ.val := by
    refine ⟨fun I => ?_⟩
    have hv : Measurable (fun φ => I.restrict (fun f => T f φ)) :=
      Measurable.of_eval (fun i : I => (Lp.stronglyMeasurable (T (i : L2))).measurable)
    refine ⟨hv.aemeasurable, isGaussian_of_isGaussian_map (fun L => ?_)⟩
    let c : I → ℝ := fun i => L (Pi.single i 1)
    have hL (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      calc
        L x = L (∑ i : I, x i • Pi.single i 1) := congrArg L (pi_eq_sum_univ' x)
        _ = ∑ i : I, c i * x i := by
          simp only [map_sum, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hg : HasGaussianLaw (fun φ => L (I.restrict (fun f => T f φ))) μ.val := by
      apply (hgauss (∑ i : I, c i • (i : L2))).congr
      filter_upwards [hsum I c] with φ hφ
      exact hφ.trans (hL _).symm
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
      hv.aemeasurable]
    exact hg.isGaussian_map
  -- Centering passes through the extension by continuity of the `L²` integral.
  let one : Lp ℝ 2 μ.val :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ.val _) 1
  have hint (v : Lp ℝ 2 μ.val) : inner ℝ one v = ∫ φ, v φ ∂μ.val := by
    simpa only [Measure.restrict_univ] using
      MeasureTheory.L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ.val _) v
  have hmean (f : L2) : (∫ φ, T f φ ∂μ.val) = 0 := by
    rw [← hint]
    apply hdense.induction (P := fun f => inner ℝ one (T f) = 0) ?_ ?_ f
    · rintro _ ⟨g, rfl⟩
      rw [hT, hint, integral_congr_ae (hE g)]
      exact (hmom g).2.2
    · exact isClosed_eq (continuous_const.inner T.continuous) continuous_const
  -- Choose Borel representatives agreeing pointwise with evaluation on the inclusion range.
  let W : L2 → HDual → ℝ := fun f =>
    if h : ∃ g : H, ι.val g = f then evaluation h.choose else (T f : HDual → ℝ)
  have hW (f : L2) : W f =ᵐ[μ.val] (T f : HDual → ℝ) := by
    dsimp only [W]
    split_ifs with h
    · have ht : T f = E h.choose :=
        (congrArg T h.choose_spec).symm.trans (hT h.choose)
      rw [ht]
      exact (hE h.choose).symm
    · exact ae_eq_rfl
  have hWmeas (f : L2) : Measurable (W f) := by
    dsimp only [W]
    split_ifs
    · exact measurable_evaluation _
    · exact (Lp.stronglyMeasurable _).measurable
  have hW_evaluation (f : H) (φ : HDual) : W (ι.val f) φ = evaluation f φ := by
    have hex : ∃ g : H, ι.val g = ι.val f := ⟨f, rfl⟩
    dsimp only [W]
    rw [dite_eq_left hex, hinj hex.choose_spec]
  refine ⟨W, ⟨hWmeas, hjoint.congr (fun f => (hW f).symm), ?_, ?_, ?_⟩, hW_evaluation⟩
  · intro f
    exact ⟨((Lp.memLp (T f)).integrable one_le_two).congr (hW f).symm,
      (integral_congr_ae (hW f)).trans (hmean f)⟩
  · -- Linearity in `L²` becomes the fixed-test almost-sure identity.
    intro a b f g
    have hadd := Lp.coeFn_add (a • T f) (b • T g)
    filter_upwards [hW (a • f + b • g), hW f, hW g,
      hadd, Lp.coeFn_smul a (T f), Lp.coeFn_smul b (T g)] with φ hab hf hg ha hs ht
    rw [hab, map_add, map_smul, map_smul, ha, Pi.add_apply,
      hs, ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hf, hg]
  · -- The isometry preserves covariance, including integrability of the product.
    intro f g
    have hp : (fun φ => W f φ * W g φ) =ᵐ[μ.val]
        fun φ => T f φ * T g φ := (hW f).mul (hW g)
    refine ⟨((Lp.memLp (T f)).integrable_mul (Lp.memLp (T g))).congr hp.symm, ?_⟩
    rw [integral_congr_ae hp, ← T.inner_map_map f g, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall (fun φ => Real.inner_apply _ _)

/-- Canonical evaluations extend to white noise with pointwise agreement on
the inclusion range (`sec:WNsetting`). -/
theorem exists_white_noise_extension_provider (ι : Inclusion) (μ : CanonicalMeasure ι) :
    ∃ W : L2 → HDual → ℝ, IsWhiteNoise μ.val W ∧
      ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ :=
  CanonicalMeasure.exists_white_noise_extension ι μ

end HermiteSobolev

end

end
