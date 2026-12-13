module

public import GaussianAnalysis.Frozen.BI.A2SpatialConvolution.RealL2Translation
public import GaussianAnalysis.Frozen.BI.A2SpatialConvolution.ConvolveL2
public import GaussianAnalysis.Frozen.BI.A2SpatialConvolution.ProductL2Translation

public import GaussianAnalysis.Operators.SpatialTranslation
public import GaussianAnalysis.Operators.L2Integration
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Data.List.FinRange
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Translation averages defining spatial convolution; [BI-6.1]. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal InnerProductSpace ContDiff

namespace GaussianAnalysis

/-! ### Translation isometries and their Bochner averages -/



/-- The spatial translation isometries have the usual representative and are
strongly continuous; [BI-6.1]. -/
theorem realL2Translation_properties_provider (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (∀ v, (realL2Translation v f : ℝ → ℝ) =ᵐ[volume]
      fun x => f (x - v)) ∧
    Continuous (fun v : ℝ => realL2Translation v f) ∧
    realL2Translation 0 f = f ∧
    (∀ u v, realL2Translation u (realL2Translation v f) =
      realL2Translation (u + v) f) := by
  -- Translation has the usual representative by measure-preserving composition.
  have hrep : ∀ v, (realL2Translation v f : ℝ → ℝ) =ᵐ[volume]
      fun x => f (x - v) := fun v =>
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume v)
  -- Approximate by continuous compactly supported tests, then use translation isometry.
  have hcont : Continuous (fun v : ℝ => realL2Translation v f) :=
    continuous_l2_translation volume f
  -- The identity and group law follow from composition of the translating maps.
  have hzero : realL2Translation 0 f = f := by
    change Lp.compMeasurePreserving (fun x : ℝ => x - 0) _ f = f
    have heq : (fun x : ℝ => x - 0) = id := funext sub_zero
    simp only [heq]
    exact Lp.compMeasurePreserving_id_apply f
  have hadd : ∀ u v, realL2Translation u (realL2Translation v f) =
      realL2Translation (u + v) f := by
    intro u v
    change Lp.compMeasurePreserving (fun x : ℝ => x - u) _
      (Lp.compMeasurePreserving (fun x : ℝ => x - v) _ f) =
      Lp.compMeasurePreserving (fun x : ℝ => x - (u + v)) _ f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have heq : ((fun x : ℝ => x - v) ∘ (fun x : ℝ => x - u)) =
        (fun x : ℝ => x - (u + v)) := by
      funext x
      dsimp only [Function.comp_apply]
      ring
    simp only [heq]
  exact ⟨hrep, hcont, hzero, hadd⟩

namespace RealMollifier

variable (φ : RealMollifier)



/-- Basic rescaled-mollifier property used in spatial smoothing; [BI-3.1]. -/
theorem rescale_integrable (ε : {a : ℝ // 0 < a}) :
    Integrable (φ.rescale ε) :=
  (φ.integrable.comp_div ε.property.ne').const_mul _

/-- Basic rescaled-mollifier property used in spatial smoothing; [BI-3.1]. -/
theorem rescale_nonneg (ε : {a : ℝ // 0 < a}) (v : ℝ) :
    0 ≤ φ.rescale ε v :=
  mul_nonneg (inv_nonneg.mpr ε.property.le) (φ.nonneg _)

/-- Basic rescaled-mollifier property used in spatial smoothing; [BI-3.1]. -/
theorem rescale_integral (ε : {a : ℝ // 0 < a}) :
    ∫ v, φ.rescale ε v = 1 := by
  change (∫ v : ℝ, (ε : ℝ)⁻¹ * φ.toFun (v / (ε : ℝ))) = 1
  rw [integral_const_mul, Measure.integral_comp_div,
    φ.integral_eq_one, abs_of_pos ε.property, smul_eq_mul, mul_one,
    inv_mul_cancel₀ ε.property.ne']

/-- The translation average defining spatial smoothing is Bochner integrable
for every L² vector; [BI-3.1], [BI-6.1]. -/
theorem convolveL2_integrable_provider (ε : {a : ℝ // 0 < a})
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun v : ℝ => φ.rescale ε v • realL2Translation v f) := by
  -- The orbit is continuous and has constant norm, so the density dominates it.
  have hcont := (realL2Translation_properties_provider f).2.1
  exact (rescale_integrable φ ε).smul_bdd ‖f‖ hcont.aestronglyMeasurable
    (Eventually.of_forall fun v => le_of_eq ((realL2Translation v).norm_map f))

/-- Spatial smoothing is linear and is an L² contraction;
[BI-3.1], [BI-6.1], [BI-7.1]. -/
theorem convolveL2_linear_contraction_provider (ε : {a : ℝ // 0 < a}) :
    (∀ f g, φ.convolveL2 ε (f + g) =
      φ.convolveL2 ε f + φ.convolveL2 ε g) ∧
    (∀ (c : ℝ) f, φ.convolveL2 ε (c • f) = c • φ.convolveL2 ε f) ∧
    (∀ f, ‖φ.convolveL2 ε f‖ ≤ ‖f‖) := by
  -- Integrability allows linearity of the Bochner integral.
  have hadd : ∀ f g, φ.convolveL2 ε (f + g) =
      φ.convolveL2 ε f + φ.convolveL2 ε g := by
    intro f g
    simp only [convolveL2, map_add, smul_add]
    exact integral_add (φ.convolveL2_integrable_provider ε f)
      (φ.convolveL2_integrable_provider ε g)
  have hsmul : ∀ (c : ℝ) f, φ.convolveL2 ε (c • f) = c • φ.convolveL2 ε f := by
    intro c f
    simp only [convolveL2, map_smul, smul_comm (φ.rescale ε _) c]
    exact integral_smul c _
  -- Mass one and the isometry bound give contraction.
  have hnorm : ∀ f, ‖φ.convolveL2 ε f‖ ≤ ‖f‖ := by
    intro f
    calc
      ‖φ.convolveL2 ε f‖ ≤ ∫ v, ‖φ.rescale ε v • realL2Translation v f‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ v, φ.rescale ε v * ‖f‖ := by
        congr 1
        funext v
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rescale_nonneg φ ε v),
          (realL2Translation v).norm_map]
      _ = ‖f‖ := by rw [integral_mul_const, rescale_integral, one_mul]
  exact ⟨hadd, hsmul, hnorm⟩

/-- The Bochner average agrees with ordinary scalar convolution, whose
integrand is integrable at every spatial point; [BI-3.1], [BI-7.1]. -/
theorem convolveL2_coeFn_provider (ε : {a : ℝ // 0 < a})
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (∀ x : ℝ, Integrable (fun v : ℝ => φ.rescale ε v * f (x - v))) ∧
    (φ.convolveL2 ε f : ℝ → ℝ) =ᵐ[volume]
      (φ.rescale ε ⋆ (f : ℝ → ℝ)) := by

  -- Hölder gives absolute integrability at every spatial point.
  have hex := ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.lsmul ℝ ℝ)
    ((rescale_continuous φ ε).memLp_of_hasCompactSupport (p := 2) (rescale_compactSupport φ ε))
    (Lp.memLp f)
  refine ⟨hex, ?_⟩
  -- The L²-valued average has the scalar convolution as its representative.
  have hmeas : StronglyMeasurable (fun q : ℝ × ℝ => φ.rescale ε q.1 * f (q.2 - q.1)) :=
    ((rescale_continuous φ ε).stronglyMeasurable.comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable f).comp_measurable (measurable_snd.sub measurable_fst))
  have hr (v : ℝ) : ((φ.rescale ε v • realL2Translation v f : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
      fun x => φ.rescale ε v * f (x - v) := by
    filter_upwards [Lp.coeFn_smul (φ.rescale ε v) (realL2Translation v f),
      (realL2Translation_properties_provider f).1 v] with x hx hτ
    simpa only [Pi.smul_apply, smul_eq_mul, hτ] using hx
  have hi := integral_l2_coeFn volume volume _ _ (φ.convolveL2_integrable_provider ε f) hmeas hr
  filter_upwards [hi] with x hx
  exact hx.2

/-- Both the mollifier and its autocorrelation are strong approximate
identities on L²; [BI-6.1], [BI-6.2], [BI-7.1]. -/
theorem convolveL2_tendsto_provider (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun ε : {a : ℝ // 0 < a} => φ.convolveL2 ε f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) ∧
    Tendsto (fun ε : {a : ℝ // 0 < a} =>
      φ.convolveL2 ε (φ.convolveL2 ε f))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 f) := by
  let l := comap (Subtype.val : {a : ℝ // 0 < a} → ℝ) (𝓝[>] (0 : ℝ))
  have hε : Tendsto (fun ε : {a : ℝ // 0 < a} => (ε : ℝ)) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hcont := (realL2Translation_properties_provider f).2.1
  -- Rescaling fixes the density while the translations approach zero.
  have hchange (ε : {a : ℝ // 0 < a}) : φ.convolveL2 ε f =
      ∫ w : ℝ, φ.toFun w • realL2Translation ((ε : ℝ) * w) f := by
    let H := fun w : ℝ => φ.toFun w • realL2Translation ((ε : ℝ) * w) f
    have heq : (fun v : ℝ => φ.rescale ε v • realL2Translation v f) =
        fun v => (ε : ℝ)⁻¹ • H (v / (ε : ℝ)) := by
      funext v
      simp only [rescale, H, smul_smul, mul_div_cancel₀ _ ε.property.ne']
    rw [convolveL2, heq, integral_smul, Measure.integral_comp_div,
      abs_of_pos ε.property, smul_smul, inv_mul_cancel₀ ε.property.ne', one_smul]
  -- Dominated convergence uses the fixed integrable density and isometry bound.
  have hlim : Tendsto (fun ε : {a : ℝ // 0 < a} =>
      ∫ w : ℝ, φ.toFun w • realL2Translation ((ε : ℝ) * w) f) l
      (𝓝 (∫ w : ℝ, φ.toFun w • f)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖φ.toFun w‖ * ‖f‖)
    · exact Eventually.of_forall fun ε =>
        (φ.smooth.continuous.smul (hcont.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun w => by
        rw [norm_smul, (realL2Translation _).norm_map]
    · exact φ.integrable.norm.mul_const _
    · exact Eventually.of_forall fun w => by
        have ht := (hcont.tendsto 0).comp (by simpa only [zero_mul] using hε.mul_const w)
        simpa only [Function.comp_apply, zero_mul, (realL2Translation_properties_provider f).2.2.1]
          using tendsto_const_nhds.smul ht
  have hfirst : Tendsto (fun ε : {a : ℝ // 0 < a} => φ.convolveL2 ε f) l (𝓝 f) := by
    simpa only [hchange, integral_smul_const, φ.integral_eq_one, one_smul] using hlim
  -- Apply contraction to the changing input for the second smoothing.
  have hdist : ∀ ε : {a : ℝ // 0 < a},
      dist (φ.convolveL2 ε (φ.convolveL2 ε f)) f ≤ 2 * dist (φ.convolveL2 ε f) f := by
    intro ε
    obtain ⟨hadd, hsmul, hnorm⟩ := φ.convolveL2_linear_contraction_provider ε
    have hsub : φ.convolveL2 ε (φ.convolveL2 ε f - f) =
        φ.convolveL2 ε (φ.convolveL2 ε f) - φ.convolveL2 ε f := by
      rw [sub_eq_add_neg, hadd]
      have hneg : φ.convolveL2 ε (-f) = -φ.convolveL2 ε f := by
        simpa only [neg_one_smul] using hsmul (-1) f
      rw [hneg, ← sub_eq_add_neg]
    calc
      dist (φ.convolveL2 ε (φ.convolveL2 ε f)) f ≤
          dist (φ.convolveL2 ε (φ.convolveL2 ε f)) (φ.convolveL2 ε f) +
            dist (φ.convolveL2 ε f) f := dist_triangle _ _ _
      _ ≤ dist (φ.convolveL2 ε f) f + dist (φ.convolveL2 ε f) f := by
        apply add_le_add _ le_rfl
        simpa only [dist_eq_norm, hsub] using hnorm (φ.convolveL2 ε f - f)
      _ = 2 * dist (φ.convolveL2 ε f) f := (two_mul _).symm
  refine ⟨hfirst, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hdist
    (by simpa only [mul_zero] using
      (tendsto_iff_dist_tendsto_zero.mp hfirst).const_mul 2)

end RealMollifier

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ]



/-- Product-space translations are strongly continuous isometries, with no
topological assumption on the untouched parameter space; [BI-6.1]. -/
theorem productL2Translation_properties_provider (n : ℕ)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    (∀ v, (productL2Translation μ n v f : S × (Fin n → ℝ) → ℝ)
      =ᵐ[μ.prod volume] fun q => f (q.1, q.2 - v)) ∧
    Continuous (fun v : Fin n → ℝ => productL2Translation μ n v f) ∧
    productL2Translation μ n 0 f = f ∧
    (∀ u v, productL2Translation μ n u (productL2Translation μ n v f) =
      productL2Translation μ n (u + v) f) := by
  -- Measure-preserving composition identifies representatives.
  have hrep : ∀ v, (productL2Translation μ n v f : S × (Fin n → ℝ) → ℝ)
      =ᵐ[μ.prod volume] fun q => f (q.1, q.2 - v) :=
    fun _ => Lp.coeFn_compMeasurePreserving f _
  -- Sectionwise spatial approximation and Fubini supply continuity.
  have hcont : Continuous (fun v => productL2Translation μ n v f) :=
    continuous_prod_spatial_translation μ n f
  have hzero : productL2Translation μ n 0 f = f := by
    change Lp.compMeasurePreserving (Prod.map id (fun z : Fin n → ℝ => z - 0)) _ f = f
    have heq : Prod.map id (fun z : Fin n → ℝ => z - 0) = (id : S × (Fin n → ℝ) → _) := by
      funext q
      change (q.1, q.2 - 0) = q
      rw [sub_zero, Prod.eta]
    simp only [heq]
    exact Lp.compMeasurePreserving_id_apply f
  -- Composition of the spatial maps gives the additive group law.
  have hadd : ∀ u v, productL2Translation μ n u (productL2Translation μ n v f) =
      productL2Translation μ n (u + v) f := by
    intro u v
    change Lp.compMeasurePreserving (Prod.map id (fun z : Fin n → ℝ => z - u)) _
      (Lp.compMeasurePreserving (Prod.map id (fun z : Fin n → ℝ => z - v)) _ f) =
      Lp.compMeasurePreserving (Prod.map id (fun z : Fin n → ℝ => z - (u + v))) _ f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have heq : (Prod.map id (fun z : Fin n → ℝ => z - v) ∘
        Prod.map id (fun z : Fin n → ℝ => z - u)) =
        (Prod.map id (fun z : Fin n → ℝ => z - (u + v)) : S × (Fin n → ℝ) → _) := by
      funext q
      change (q.1, (q.2 - u) - v) = (q.1, q.2 - (u + v))
      congr 1
      abel
    simp only [heq]
  exact ⟨hrep, hcont, hzero, hadd⟩

end GaussianAnalysis
