module
public import KPZInvariance.Frozen.BI.K14aMollifiedExpansion.MollifiedInitialChaosKernel
public import KPZInvariance.Frozen.BI.K14aMollifiedExpansion.InitialChronologicalKernelSpace
public import KPZInvariance.Frozen.BI.K14aMollifiedExpansion.IsInitialChaosAction
public import KPZInvariance.Frozen.BI.K14aMollifiedExpansion.PathChronologicalKernel

public import KPZInvariance.Chaos.KernelBounds
public import GaussianAnalysis.Operators.Restriction
public import GreensCDRP.WalshChaos.ChaosIsometry
public import GreensCDRP.MeasureTheory.MomentKernelFibers
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import GaussianAnalysis.MultipleIntegral.OffDiagonalDensity
public import GreensCDRP.GaussianAdapters.PlaneSplitting
public import KPZInvariance.Mollified.PathKernels
public import GaussianAnalysis.MultipleIntegral.Exponential
public import GaussianAnalysis.Operators.SpatialConvolution
public import GreensCDRP.GaussianAdapters.Predicates
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import GreensCDRP.Polymer.BrownianLevelDensity
public import GreensCDRP.WalshChaos.RhoKReflection
public import GreensCDRP.WalshChaos.HeatKernelTransforms
public import PathLaws.Brownian.BridgeDisintegrationAux
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩





section Restriction
variable {A : Type*}
variable [MeasurableSpace A]
variable (μ : Measure A)

/-- The separate-variable L² tensor is continuous in all its factors; this supplies the continuous path-indexed kernels
in [BI-6.1]. -/
theorem continuous_tensorLp [SigmaFinite μ]
    (n : ℕ) : Continuous (GaussianAnalysis.tensorLp μ n) := by
  exact GaussianAnalysis.continuous_tensorLp μ n

/-- Restriction to a measurable region is a bounded linear map on L²; [BI-6.1] uses the chronological region. -/
noncomputable def kernelRestriction (D : Set A)
    (hD : MeasurableSet D) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  GaussianAnalysis.lpRestriction μ D hD

/-- The chronological restriction retains its literal representative; [BI-6.1]. -/
theorem kernelRestriction_coe (D : Set A)
    (hD : MeasurableSet D)
    (f : Lp ℝ 2 μ) : (kernelRestriction μ D hD f : A → ℝ) =ᵐ[μ] D.indicator (fun a => f a) :=
  GaussianAnalysis.lpRestriction_coe μ D hD f

end Restriction

/-- Strict chronology is a measurable condition on the finite time tuple; [BI-6.1]. -/
theorem measurableSet_kernelChronology (n : ℕ) : MeasurableSet {z : Fin n → ℝ × ℝ | StrictMono (fun i => (z i).1)} := by
  simp only [StrictMono, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt ((measurable_pi_apply i).fst) ((measurable_pi_apply j).fst)

section ScalarTensors
variable {Ω E : Type*}
variable [MeasurableSpace Ω]
variable [NormedAddCommGroup E]
variable [NormedSpace ℝ E]
variable (P : Measure Ω)

/-- Tensoring an initial scalar L² class with a deterministic kernel; [BI-6.1]. -/
noncomputable def scalarKernelTensor : E →L[ℝ] Lp ℝ 2 P →L[ℝ] Lp E 2 P :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip).compLpL₂ 2 P

/-- The scalar kernel tensor is represented almost everywhere by scalar multiplication; [BI-6.1]. -/
theorem scalarKernelTensor_coe (g : E)
    (a : Lp ℝ 2 P) : (scalarKernelTensor P g a : Ω → E) =ᵐ[P] fun ω => a ω • g :=
  ContinuousLinearMap.coeFn_compLp _ _

/-- The norm of a scalar kernel tensor is the product of the two factor norms; [BI-6.1]. -/
theorem scalarKernelTensor_norm (g : E)
    (a : Lp ℝ 2 P) : ‖scalarKernelTensor P g a‖ = ‖a‖ * ‖g‖ := by
  have he : eLpNorm (scalarKernelTensor P g a : Ω → E) 2 P = eLpNorm (‖g‖ • (a : Ω → ℝ)) 2 P := by
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) ((Lp.aestronglyMeasurable a).const_smul ‖g‖)
    filter_upwards [scalarKernelTensor_coe P g a] with ω hω
    rw [hω, norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, norm_norm]
    exact mul_comm _ _
  rw [Lp.norm_def, he]
  have hnorm : eLpNorm (‖g‖ • (a : Ω → ℝ)) 2 P = eLpNorm (‖g‖ • a : Lp ℝ 2 P) 2 P :=
    eLpNorm_congr_ae (Filter.EventuallyEq.symm (Lp.coeFn_smul ‖g‖ a))
  rw [hnorm, ← Lp.norm_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg g), mul_comm]

/-- Apply a bounded operator to initial-measurable chronological kernels; [BI-6.1]. -/
noncomputable def initialChronologicalLift (B : Ω → C(ℝ, ℝ))
    (n : ℕ)
    (N : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] E) :
    initialChronologicalKernelSpace P B n →L[ℝ] lpMeas E ℝ (MeasurableSpace.comap B inferInstance) 2 P := by
  let R := (N.compLpL 2 P).comp (initialChronologicalKernelSpace P B n).subtypeL
  have hR (K : initialChronologicalKernelSpace P B n) : (R K : Ω → E) =ᵐ[P] fun ω => N (K.1 ω) := N.coeFn_compLp K.1
  exact R.codRestrict (lpMeas E ℝ (MeasurableSpace.comap B inferInstance) 2 P) fun K =>
    (N.continuous.comp_aestronglyMeasurable K.2.1).congr (Filter.EventuallyEq.symm (hR K))

/-- The lifted operator agrees with its pointwise action; [BI-6.1]. -/
theorem initialChronologicalLift_coe (B : Ω → C(ℝ, ℝ))
    (n : ℕ)
    (N : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] E)
    (K : initialChronologicalKernelSpace P B n) : ((initialChronologicalLift P B n N K).1 : Ω → E) =ᵐ[P] fun ω => N (K.1 ω) :=
  N.coeFn_compLp K.1

end ScalarTensors

section InitialKernels
variable {Ω : Type*}
variable [MeasurableSpace Ω]
variable (P : Measure Ω)
variable (B : Ω → C(ℝ, ℝ))

/-- Initial chronological kernels form a closed subspace of joint L²; [BI-6.1]. -/
theorem isClosed_initialChronologicalKernelSpace (hB : Measurable B)
    (n : ℕ) : IsClosed (initialChronologicalKernelSpace P B n : Set (Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)) := by
  let R := kernelRestriction volume _ (measurableSet_kernelChronology n)
  have heq :
      (initialChronologicalKernelSpace P B n : Set (Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)) =
          {K : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P |
            AEStronglyMeasurable[MeasurableSpace.comap B inferInstance] (K : Ω → Lp ℝ 2 volume) P}
          ∩ {K | R.compLp K = K} := by
    ext K
    constructor
    · intro hK
      refine ⟨hK.1, Lp.ext ?_⟩
      filter_upwards [R.coeFn_compLp K, hK.2] with ω hω hc
      rw [hω]
      apply Lp.ext
      filter_upwards [kernelRestriction_coe volume _ (measurableSet_kernelChronology n) (K ω), hc] with z hz hc
      by_cases h : StrictMono (fun i => (z i).1)
      · exact hz.trans (Set.indicator_of_mem h _)
      · exact hz.trans ((Set.indicator_of_notMem h _).trans (hc h).symm)
    · rintro ⟨hm, hfix⟩
      refine ⟨hm, ?_⟩
      have hrep := R.coeFn_compLp K
      rw [hfix] at hrep
      filter_upwards [hrep] with ω hω
      have hz : (K ω : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume] R (K ω) :=
        Eventually.of_forall (congrFun (congrArg (fun f : Lp ℝ 2 volume =>
          (f : (Fin n → ℝ × ℝ) → ℝ)) hω))
      filter_upwards [hz, kernelRestriction_coe volume _ (measurableSet_kernelChronology n) (K ω)] with z hz hR hn
      exact hz.trans (hR.trans (Set.indicator_of_notMem hn _))
  rw [heq]
  exact (isClosed_aestronglyMeasurable hB.comap_le).inter (isClosed_eq (R.compLpL 2 P).continuous continuous_id)

/-- Elementary initial tensors retain chronological support; [BI-6.1]. -/
theorem scalarKernelTensor_mem_initialChronologicalKernelSpace (n : ℕ)
    (a : lpMeas ℝ ℝ (MeasurableSpace.comap B inferInstance) 2 P)
    (g : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
    (hg : ∀ᵐ z : Fin n → ℝ × ℝ ∂volume, ¬ StrictMono (fun i => (z i).1) → g z = 0) :
    scalarKernelTensor P g a.1 ∈ initialChronologicalKernelSpace P B n := by
  refine ⟨(a.2.smul_const g).congr (Filter.EventuallyEq.symm (scalarKernelTensor_coe P g a.1)), ?_⟩
  filter_upwards [scalarKernelTensor_coe P g a.1] with ω hω
  rw [hω]
  filter_upwards [Lp.coeFn_smul (a.1 ω) g, hg] with z hz hgz hn
  simp only [hz, Pi.smul_apply, hgz hn, smul_zero]

/-- Project an initial-measurable kernel onto the chronological region; [BI-6.1]. -/
noncomputable def initialChronologicalProjection (n : ℕ) :
    lpMeas (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ℝ (MeasurableSpace.comap B inferInstance) 2 P →L[ℝ]
      initialChronologicalKernelSpace P B n := by
  let R :=
    kernelRestriction (volume : Measure (Fin n → ℝ × ℝ)) {z | StrictMono (fun i => (z i).1)}
      (measurableSet_kernelChronology n)
  let L :=
    (R.compLpL 2 P).comp
      (lpMeas (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ℝ (MeasurableSpace.comap B inferInstance) 2 P).subtypeL
  have hL (K) : (L K : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) =ᵐ[P] fun ω => R (K.1 ω) := R.coeFn_compLp K.1
  refine L.codRestrict (initialChronologicalKernelSpace P B n) fun K => ⟨?_, ?_⟩
  · exact (R.continuous.comp_aestronglyMeasurable K.property).congr (Filter.EventuallyEq.symm (hL K))
  · filter_upwards [hL K] with ω hω
    rw [hω]
    filter_upwards [kernelRestriction_coe volume _ (measurableSet_kernelChronology n) (K.1 ω)] with z hz
    intro hn
    exact hz.trans (Set.indicator_of_notMem hn _)

/-- The chronological projection agrees with pointwise restriction; [BI-6.1]. -/
theorem initialChronologicalProjection_coe (n : ℕ)
    (K : lpMeas (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ℝ (MeasurableSpace.comap B inferInstance) 2 P) :
    ((initialChronologicalProjection P B n K).1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) =ᵐ[P] fun ω =>
      kernelRestriction volume _ (measurableSet_kernelChronology n) (K.1 ω) :=
  ContinuousLinearMap.coeFn_compLp _ _

/-- The projection fixes every initial chronological kernel; [BI-6.1]. -/
theorem initialChronologicalProjection_fix (n : ℕ)
    (K : initialChronologicalKernelSpace P B n) : initialChronologicalProjection P B n ⟨K.1, K.2.1⟩ = K := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [initialChronologicalProjection_coe P B n ⟨K.1, K.2.1⟩, K.2.2] with ω hω hc
  rw [hω]
  apply Lp.ext
  filter_upwards [kernelRestriction_coe volume _ (measurableSet_kernelChronology n) (K.1 ω), hc] with z hz hc
  by_cases hm : StrictMono (fun i => (z i).1)
  · exact hz.trans (Set.indicator_of_mem hm _)
  · exact hz.trans ((Set.indicator_of_notMem hm _).trans (hc hm).symm)

end InitialKernels

/-- Pointwise application of a linear isometry preserves Bochner L² norms; [BI-6.1]. -/
theorem norm_compLp_isometry {A E F : Type*}
    [mA : MeasurableSpace A]
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (μ : Measure A)
    (T : E →ₗᵢ[ℝ] F)
    (f : Lp E 2 μ) : ‖T.toContinuousLinearMap.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [T.toContinuousLinearMap.coeFn_compLp f] with a ha
  rw [ha]
  exact T.norm_map _

/-- A linearly bounded initial path makes every mollified endpoint heat integral finite, as used in [BI-6.1]. -/
theorem mollifiedInitialProfile_endpoint_integrable (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (B : C(ℝ, ℝ))
    (hB : PathLaws.HasTwoSidedLinearEnvelope (fun _ : Unit => B) 1)
    (n : ℕ)
    (s : ℝ)
    (T : {a : ℝ // 0 < a})
    (x : ℝ)
    (r u : Fin n → ℝ) :
    Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * mollifiedInitialProfile φ ε B y) := by
  obtain ⟨A, _, hA⟩ := hB
  have hM : Integrable (fun v => φ.rescale ε v * |v|) :=
    ((φ.rescale_properties_provider ε).1.continuous.mul continuous_abs).integrable_of_hasCompactSupport
      ((rescale_hasCompactSupport_provider φ ε).mul_right)
  let M := ∫ v, φ.rescale ε v * |v|
  let C := 2 * A + 2 * M
  have hheight (y : ℝ) : mollifiedHeight φ ε B y ≤ C + |y| := by
    have hsplit :
        (fun v => φ.rescale ε v * (2 * A + |y| + 2 * |v|)) = (fun v => φ.rescale ε v * (2 * A + |y|)) +
          (fun v => 2 * (φ.rescale ε v * |v|)) := by
      funext v
      simp only [Pi.add_apply]
      ring
    have hi : Integrable (fun v => φ.rescale ε v * (2 * A + |y| + 2 * |v|)) := by
      rw [hsplit]
      exact ((φ.rescale_integrable ε).mul_const (2 * A + |y|)).add (hM.const_mul 2)
    have hle (v : ℝ) : φ.rescale ε v * (B (y - v) - B (-v)) ≤ φ.rescale ε v * (2 * A + |y| + 2 * |v|) := by
      apply mul_le_mul_of_nonneg_left _ ((φ.rescale_properties_provider ε).2.2.1 v)
      have h1 := hA () (y - v)
      have h2 := hA () (-v)
      have h3 := abs_sub y v
      have h4 := le_abs_self (B (y - v))
      have h5 := neg_le_abs (B (-v))
      simp only [one_mul, abs_neg] at h1 h2
      linarith only [h1, h2, h3, h4, h5]
    have hh := integral_mono (mollifiedHeight_integrable_provider φ ε B y) hi hle
    change mollifiedHeight φ ε B y ≤ _ at hh
    have heq : (∫ v, φ.rescale ε v * (2 * A + |y| + 2 * |v|)) = C + |y| := by
      rw
        [hsplit, integral_add' ((φ.rescale_integrable ε).mul_const _) (hM.const_mul 2), integral_mul_const,
          integral_const_mul, φ.rescale_integral, one_mul]
      dsimp [C, M]
      ring
    exact hh.trans_eq heq
  let g (y : ℝ) := Real.exp (-C) * mollifiedInitialProfile φ ε B y
  have hg : StronglyMeasurable g :=
    (continuous_const.mul (mollifiedHeight_smooth_provider φ ε B).2.1.continuous.rexp).stronglyMeasurable
  have hgbound (y : ℝ) : ‖g y‖ ≤ Real.exp |y| := by
    change ‖Real.exp (-C) * Real.exp (mollifiedHeight φ ε B y)‖ ≤ _
    rw [← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    linarith only [hheight y]
  have hiraw : Integrable (fun y =>
      GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * g y) := by
    simpa only [smul_eq_mul] using rhoK_integrable g hg hgbound n s (s + T) x (fun i => (r i, u i))
  have hi := hiraw.const_mul (Real.exp C)
  apply hi.congr
  apply Eventually.of_forall
  intro y
  change Real.exp C * (GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * g y) = _
  dsimp [g]
  rw [mul_left_comm (Real.exp C), ← mul_assoc (Real.exp C), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Splitting off a final finite-tuple coordinate gives iterated Lebesgue integration; [BI-6.1]. -/
theorem lintegral_fin_snoc (n : ℕ)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hF : Measurable F) : (∫⁻ a, F a) = ∫⁻ u : Fin n → ℝ, ∫⁻ y : ℝ, F (Fin.snoc (α := fun _ => ℝ) u y) := by
  have hs :
      MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
        (volume : Measure (Fin (n + 1) → ℝ)) ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ =>
    volume) (Fin.last n)
  have he := hs.symm.lintegral_comp (f := F) hF
  rw
    [lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin n → ℝ)))
        (fun p => F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm p))
        (hF.comp hs.symm.measurable).aemeasurable]
    at he
  rw [← he]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro y
  congr 1
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last]
  rfl

/-- The finite reference-path densities are the chronological heat product; [BI-6.1]. -/
theorem brownian_grid_rhoK_lintegral (ν : StandardWienerLaw)
    (n : ℕ)
    (τ : Fin (n + 2) → ℝ≥0)
    (hτ : StrictMono τ)
    (h0 : τ 0 = 0)
    (x : ℝ)
    (b : ℝ → ℝ≥0∞)
    (hb : Measurable b)
    (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, b (x + w (τ (Fin.last (n + 1)))) * ∏ i : Fin n, f i (x + w (τ i.succ.castSucc)) ∂ν.1.toMeasure) =
      ∫⁻ u : Fin n → ℝ,
        ∫⁻ y : ℝ,
          ENNReal.ofReal (GreensCDRP.rhoK n 0 x (τ (Fin.last (n + 1))) y (fun i => (τ i.succ.castSucc, u i))) * b y *
            ∏ i, f i (u i) := by
  let H : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun a => b (a (Fin.last n)) * ∏ i, f i (a i.castSucc)
  have hH : Measurable H :=
    (hb.comp (measurable_pi_apply _)).mul (Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply _)))
  let D : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
    fun a =>
      ENNReal.ofReal
        (∏ i : Fin (n + 1), GreensCDRP.heat ((τ i.succ : ℝ) - (τ i.castSucc : ℝ))
            ((Fin.cons x a : Fin (n + 2) → ℝ) i.succ - (Fin.cons x a : Fin (n + 2) → ℝ) i.castSucc))
  have hD : Measurable D := by
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_prod
    intro i _
    have hc : Continuous (GreensCDRP.heat ((τ i.succ : ℝ) - (τ i.castSucc : ℝ))) := by
      unfold GreensCDRP.heat
      fun_prop
    apply hc.measurable.comp
    exact (measurable_pi_apply i).sub (Fin.cases measurable_const (fun j => measurable_pi_apply j) i.castSucc)
  have hmap := GreensCDRP.brownian_grid_level_density ν.1 ν.2 τ hτ h0 x
  have hrepr (u : Fin n → ℝ) (y : ℝ) :
      D (Fin.snoc (α := fun _ => ℝ) u y) =
        ENNReal.ofReal (GreensCDRP.rhoK n 0 x (τ (Fin.last (n + 1))) y (fun i => (τ i.succ.castSucc, u i))) := by
    have hq :
        Fin.cons (0, x) (Fin.snoc (fun i : Fin n => ((τ i.succ.castSucc : ℝ), u i)) ((τ (Fin.last (n + 1)) : ℝ), y)) =
          fun i : Fin (n + 2) => ((τ i : ℝ), (Fin.cons x (Fin.snoc u y) : Fin (n + 2) → ℝ) i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, h0, NNReal.coe_zero]
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · simp only [Fin.cons_succ, Fin.snoc_last]
          rfl
        · simp only [Fin.cons_succ, Fin.snoc_castSucc, Fin.castSucc_succ]
    unfold GreensCDRP.rhoK
    rw [hq]
  calc
    _ = ∫⁻ a, H a ∂(ν.1.toMeasure.map (fun w : C(ℝ≥0, ℝ) =>
        fun i : Fin (n + 1) => x + w (τ i.succ))) := by
      have hm : Measurable (fun w : C(ℝ≥0, ℝ) =>
          fun i : Fin (n + 1) => x + w (τ i.succ)) :=
        .of_eval fun i => measurable_const.add (ContinuousMap.measurable_eval _)
      rw [lintegral_map hH hm]
      apply lintegral_congr
      intro w
      simp only [H, Fin.succ_last, Fin.castSucc_succ]
    _ = ∫⁻ a, D a * H a := by
      rw [hmap]
      exact lintegral_withDensity_eq_lintegral_mul _ hD hH
    _ = _ := by
      rw [lintegral_fin_snoc n (fun a => D a * H a) (hD.mul hH)]
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro y
      simp only [hrepr, H, Fin.snoc_last, Fin.snoc_castSucc, mul_assoc]

/-- Replacing a path test by its literal representative preserves every chronological tensor, as used in [BI-6.1]. -/
theorem pathChronologicalKernel_ae_eq (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (s : ℝ)
    (T : ℝ≥0)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    (n : ℕ) :
    GaussianAnalysis.chronologicalTensorKernel (pathKernel φ ε s T X : ℝ × ℝ → ℝ) n =ᵐ[volume]
      pathChronologicalKernel φ ε s T X n := by
  have hcoord :
      ∀ᵐ z : Fin n → ℝ × ℝ ∂volume, ∀ i, pathKernel φ ε s T X (z i) = frozenPathFunction s T (φ.rescale ε) X (z i) := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n =>
      (volume : Measure (ℝ × ℝ))) i).ae (pathKernel_coe_provider φ ε s T X).1
  filter_upwards [hcoord] with z hz
  simp only [GaussianAnalysis.chronologicalTensorKernel, pathChronologicalKernel, hz]

end KPZInvariance
end
