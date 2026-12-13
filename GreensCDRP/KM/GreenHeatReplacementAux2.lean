module

public import GreensCDRP.KM.GreenHeatReplacementAux
public import GreensCDRP.Noise.IndepSup
public import GreensCDRP.Noise.BandIndep
public import GreensCDRP.Noise.SigmaBasic
public import GreensCDRP.WalshChaos.RnFieldMeasurable
public import GreensCDRP.InitialConditions.GreenComposition
public import GreensCDRP.InitialConditions.HeatConvolution

@[expose] public section

/-! # Exterior kernels and measurable heat replacements

Gaussian heat integration implements Chapman--Kolmogorov at the slab
boundaries, including zero exterior durations, in `lm:Z-grid`, lane B.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal

namespace GreensCDRP

/-- A CDRP noise slab is independent of the join of its past and future
bands; the conditioning sigma-algebra for heat replacement in `lm:Z-grid`,
lane B, step 2. -/
theorem indep_noiseSigma_exterior {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (a b : ℝ) (hab : a < b) :
    Indep
      (noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a) ⊔
        noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b))
      (noiseSigma P W (a : EReal) (b : EReal) (EReal.coe_lt_coe_iff.mpr hab)) P := by
  -- The past is independent of both later bands together.
  have hpast := indep_noiseSigma_noiseSigma_top P W hW ⊥ a (EReal.bot_lt_coe a)
  have hsup :
      noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b) ⊔
        noiseSigma P W (a : EReal) (b : EReal) (EReal.coe_lt_coe_iff.mpr hab) ≤
      noiseSigma P W (a : EReal) ⊤ (EReal.coe_lt_top a) := by
    refine sup_le ?_ ?_
    · exact noiseSigma_mono P W _ _ (EReal.coe_le_coe_iff.mpr hab.le) le_rfl
    · exact noiseSigma_mono P W _ _ le_rfl le_top
  have hind := indep_of_indep_of_le_right hpast hsup
  -- The two later bands are independent, so the join lemma isolates the middle slab.
  exact GreensCDRP.indep_sup_of_indep_sup_of_indep P
    (noiseSigma_le P W hW.1 _ _ _) (noiseSigma_le P W hW.1 _ _ _)
    (noiseSigma_le P W hW.1 _ _ _) hind
    (indep_noiseSigma_noiseSigma_top P W hW a b (EReal.coe_lt_coe_iff.mpr hab)).symm

/-- Closed-time normalized CDRP evaluations are measurable in any noise
sigma-algebra containing their interval and null sets. The diagonal case
uses the defining value one; `lm:Z-grid`, lane B. -/
theorem measurable_normalizedGreen_of_containment {Ω : Type*}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (W : SpaceTimeNoise Ω) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (s y t x : ℝ) (hst : s ≤ t)
    (hnull : nullSigmaAlgebra P ≤ G)
    (hband : ∀ h : s < t, noiseSigma P W s t (EReal.coe_lt_coe_iff.mpr h) ≤ G) :
    Measurable[G] (fun ω => normalizedGreen (Z ω) 1 s y t x hst) := by
  rcases hst.lt_or_eq with hlt | rfl
  · exact (measurable_noiseSigma_rnField_apply P W Z hZ s y t x 1 hlt).mono (hband hlt) le_rfl
  · obtain ⟨hm, I, hI, hpt⟩ := hZ
    exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P hnull measurable_const
      ((ContinuousMap.measurable_eval _).comp hm) ((hpt s y s x 1 hst).2.1 rfl)

/-- Continuous spatial evaluations are jointly measurable with their
containing noise bands; `lm:Z-grid`, lane B. -/
theorem measurable_normalizedGreen_spatial {Ω : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (W : SpaceTimeNoise Ω)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (s t : ℝ) (hst : s ≤ t) (Y X : ℝ × ℝ → ℝ) (hY : Continuous Y) (hX : Continuous X)
    (hnull : nullSigmaAlgebra P ≤ G)
    (hband : ∀ h : s < t, noiseSigma P W s t (EReal.coe_lt_coe_iff.mpr h) ≤ G) :
    Measurable[G.prod inferInstance] (fun q : Ω × (ℝ × ℝ) =>
      |normalizedGreen (Z q.1) 1 s (Y q.2) t (X q.2) hst|) := by
  let : MeasurableSpace Ω := G
  have hc (ω : Ω) : Continuous (fun z : ℝ × ℝ =>
      |normalizedGreen (Z ω) 1 s (Y z) t (X z) hst|) := by
    exact ((Z ω).continuous.comp (by fun_prop)).norm
  have hm := measurable_uncurry_of_continuous_of_measurable hc
    (fun z => (@measurable_normalizedGreen_of_containment Ω G mΩ P W Z hZ
      s (Y z) t (X z) hst hnull hband).norm)
  convert hm.comp measurable_swap using 1
  funext q
  rfl

/-- A closed-time normalized CDRP kernel, including duration zero, has
integrable absolute value and absolute first moment one; `lm:Z-grid`, lane B. -/
theorem integrable_abs_normalizedGreen_mean_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (s y t x : ℝ) (hst : s ≤ t) :
    Integrable (fun ω => |normalizedGreen (Z ω) 1 s y t x hst|) P ∧
      (∫ ω, |normalizedGreen (Z ω) 1 s y t x hst| ∂P) = 1 := by
  have hp : (fun ω => |normalizedGreen (Z ω) 1 s y t x hst|) =ᵐ[P]
      fun ω => normalizedGreen (Z ω) 1 s y t x hst :=
    (isRnField_ae_positive Ω P W hW Z hZ).mono fun _ h => abs_of_pos (h s y t x 1 hst)
  rcases hst.lt_or_eq with hlt | rfl
  · obtain ⟨hi, he⟩ := isRnField_integrable_and_integral_eq_one P W hW Z hZ s y t x 1 hlt
    exact ⟨hi.abs, (integral_congr_ae hp).trans he⟩
  · obtain ⟨_, I, hI, hpt⟩ := hZ
    have he : (fun ω => normalizedGreen (Z ω) 1 s y s x hst) =ᵐ[P] fun _ => 1 :=
      (hpt s y s x 1 hst).2.1 rfl
    have hi : Integrable (fun ω => normalizedGreen (Z ω) 1 s y s x hst) P :=
      (integrable_const (1 : ℝ)).congr he.symm
    refine ⟨hi.abs, ?_⟩
    rw [integral_congr_ae hp, integral_congr_ae he, integral_const, probReal_univ, one_smul]

/-- The positive-time heat kernel is bounded by its value at zero.
This supplies finite mass before normalizing heat replacement; `lm:Z-grid`, lane B. -/
theorem heat_le_heat_zero {h : ℝ} (hh : 0 < h) (x : ℝ) : heat h x ≤ heat h 0 := by
  rw [HeatKernel.heat_eq_of_pos hh, HeatKernel.heat_eq_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.mpr
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)

/-- Integrability under a Gaussian heat measure is integrability against
its heat density; `lm:Z-grid`, lane B. -/
theorem integrable_gaussian_heat_iff {h : ℝ} (hh : 0 < h) (y : ℝ) (f : ℝ → ℝ) :
    Integrable f (gaussianReal y (NNReal.mk h hh.le)) ↔
      Integrable (fun z => heat h (z - y) * f z) := by
  have hv : NNReal.mk h hh.le ≠ 0 := fun he =>
    hh.ne' (congrArg (fun v : NNReal => (v : ℝ)) he)
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have he : (fun z => (gaussianPDF y (NNReal.mk h hh.le) z).toReal • f z) =
      (fun z => heat h (z - y) * f z) := by
    funext z
    rw [toReal_gaussianPDF, smul_eq_mul, heat_eq_centered_gaussianPDFReal hh,
      gaussianPDFReal_sub, zero_add]
  rw [he]

/-- Integration against an integrable Gaussian heat measure equals
integration against the heat density; `lm:Z-grid`, lane B. -/
theorem integral_gaussian_heat {h : ℝ} (hh : 0 < h) (y : ℝ) (f : ℝ → ℝ)
    (hi : Integrable f (gaussianReal y (NNReal.mk h hh.le))) :
    Integrable (fun z => heat h (z - y) * f z) ∧
      (∫ z, f z ∂gaussianReal y (NNReal.mk h hh.le)) = ∫ z, heat h (z - y) * f z := by
  refine ⟨(integrable_gaussian_heat_iff hh y f).mp hi, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul (show (NNReal.mk h hh.le) ≠ 0 by
    intro he
    exact hh.ne' (congrArg (fun v : NNReal => (v : ℝ)) he))]
  congr 1
  funext z
  rw [smul_eq_mul, heat_eq_centered_gaussianPDFReal hh, gaussianPDFReal_sub, zero_add]

/-- The two exterior normalized kernels times the middle heat kernel
form a positive finite, exterior-measurable weight. Heat bounds and
independence prove finiteness before normalization; `lm:Z-grid`, lane B. -/
theorem green_heat_replacement_weight {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (s y a b t x : ℝ)
    (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) :
    let μ := (gaussianReal y (NNReal.mk (a - s) (sub_nonneg.mpr hsa))).prod
      (gaussianReal x (NNReal.mk (t - b) (sub_nonneg.mpr hbt)))
    let w := fun (ω : Ω) (z : ℝ × ℝ) =>
      |normalizedGreen (Z ω) 1 s y a z.1 hsa| *
        |normalizedGreen (Z ω) 1 b z.2 t x hbt| * heat (b - a) (z.2 - z.1)
    Measurable[(noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a) ⊔
      noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)).prod inferInstance] (Function.uncurry w) ∧
      Integrable (Function.uncurry w) (P.prod μ) ∧ ∀ᵐ ω ∂P, ∀ z, 0 < w ω z := by
  intro μ w
  let A := noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a)
  let C := @noiseSigma Ω mΩ P W (b : EReal) ⊤ (EReal.coe_lt_top b)
  let G := A ⊔ C
  let : MeasurableSpace Ω := mΩ
  have hA : A ≤ mΩ := noiseSigma_le P W hW.1 _ _ _
  have hC : C ≤ mΩ := noiseSigma_le P W hW.1 _ _ _
  have hG : G ≤ mΩ := sup_le hA hC
  have hnullA : nullSigmaAlgebra P ≤ A := nullSigmaAlgebra_le_noiseSigma P W _ _ _
  have hnullC : nullSigmaAlgebra P ≤ C := nullSigmaAlgebra_le_noiseSigma P W _ _ _
  have hbandA (h : s < a) : noiseSigma P W s a (EReal.coe_lt_coe_iff.mpr h) ≤ A :=
    noiseSigma_mono P W _ _ bot_le le_rfl
  have hbandC (h : b < t) : noiseSigma P W b t (EReal.coe_lt_coe_iff.mpr h) ≤ C :=
    noiseSigma_mono P W _ _ le_rfl le_top
  have hmL := measurable_normalizedGreen_spatial P W Z hZ s a hsa
    (fun _ => y) Prod.fst continuous_const continuous_fst
    (hnullA.trans (show A ≤ G from le_sup_left))
    (fun h => (hbandA h).trans le_sup_left)
  have hmR := measurable_normalizedGreen_spatial P W Z hZ b t hbt
    Prod.snd (fun _ => x) continuous_snd continuous_const
    (hnullC.trans (show C ≤ G from le_sup_right))
    (fun h => (hbandC h).trans le_sup_right)
  have hm : Measurable[G.prod inferInstance] (Function.uncurry w) := by
    let : MeasurableSpace Ω := G
    exact (hmL.mul hmR).mul
      (((HeatKernel.continuous_heat_space _).comp (continuous_snd.sub continuous_fst)).measurable.comp measurable_snd)
  have hAC : Indep A C P := indep_of_indep_of_le_right
    (indep_noiseSigma_noiseSigma_top P W hW ⊥ a (EReal.bot_lt_coe a))
    (noiseSigma_mono P W _ _ (EReal.coe_le_coe_iff.mpr hab.le) le_rfl)
  have hsect (z : ℝ × ℝ) : Integrable (fun ω => w ω z) P ∧
      (∫ ω, w ω z ∂P) = heat (b - a) (z.2 - z.1) := by
    obtain ⟨hiL, heL⟩ := integrable_abs_normalizedGreen_mean_one P W hW Z hZ s y a z.1 hsa
    obtain ⟨hiR, heR⟩ := integrable_abs_normalizedGreen_mean_one P W hW Z hZ b z.2 t x hbt
    have hmL' : Measurable[A] (fun ω => |normalizedGreen (Z ω) 1 s y a z.1 hsa|) := by
      let : MeasurableSpace Ω := A
      exact (@measurable_normalizedGreen_of_containment Ω A mΩ P W Z hZ s y a z.1 hsa hnullA hbandA).norm
    have hmR' : Measurable[C] (fun ω => |normalizedGreen (Z ω) 1 b z.2 t x hbt|) := by
      let : MeasurableSpace Ω := C
      exact (@measurable_normalizedGreen_of_containment Ω C mΩ P W Z hZ b z.2 t x hbt hnullC hbandC).norm
    have hind : IndepFun (fun ω => |normalizedGreen (Z ω) 1 s y a z.1 hsa|)
        (fun ω => |normalizedGreen (Z ω) 1 b z.2 t x hbt|) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hAC hmL'.comap_le hmR'.comap_le
    refine ⟨(hind.integrable_mul hiL hiR).mul_const _, ?_⟩
    rw [integral_mul_const, hind.integral_fun_mul_eq_mul_integral hiL.aestronglyMeasurable
      hiR.aestronglyMeasurable, heL, heR, one_mul, one_mul]
  have hnonneg (ω : Ω) (z : ℝ × ℝ) : 0 ≤ w ω z :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (HeatKernel.heat_nonneg _ _)
  have hprodG : G.prod (inferInstance : MeasurableSpace (ℝ × ℝ)) ≤
      mΩ.prod inferInstance :=
    sup_le (measurable_fst.mono le_rfl hG).comap_le measurable_snd.comap_le
  have hm' := hm.mono hprodG le_rfl
  refine ⟨hm, (integrable_prod_iff' hm'.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => (hsect z).1, ?_⟩, ?_⟩
  · refine (integrable_const (heat (b - a) 0)).mono'
      hm'.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖∫ ω, ‖w ω z‖ ∂P‖ ≤ heat (b - a) 0
    simp_rw [Real.norm_of_nonneg (hnonneg _ _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => hnonneg ω z), (hsect z).2]
    exact heat_le_heat_zero (sub_pos.mpr hab) _
  · filter_upwards [isRnField_ae_positive Ω P W hW Z hZ] with ω hp z
    exact mul_pos (mul_pos (abs_pos.mpr (hp _ _ _ _ _ _).ne')
      (abs_pos.mpr (hp _ _ _ _ _ _).ne')) (HeatKernel.heat_pos (sub_pos.mpr hab) _)

/-- The physical CDRP log Green value has a finite mean at every strict
endpoint pair; the mean used in `lm:Z-grid`, lane B, step 2. -/
theorem green_log_mean_value_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (p : ↥strictTimeOrderedQuadruples) :
    green_log_mean_value P Z p (∫ ω, Real.log
      (greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) ∂P) := by
  have hk := HeatKernel.heat_pos (sub_pos.mpr p.2) (p.1.2.2.2 - p.1.2.1)
  have hp := (isRnField_ae_positive Ω P W hW Z hZ).mono fun _ h =>
    h p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 1 p.2.le
  have hlog := isRnField_integrable_log P W hW Z hZ
    p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 1 p.2
  have he : (fun ω => Real.log
      (greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)) =ᵐ[P]
      fun ω => Real.log (heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) +
        Real.log (normalizedGreen (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) := by
    filter_upwards [hp] with ω hω
    exact Real.log_mul hk.ne' hω.ne'
  refine ⟨?_, ((integrable_const _).add hlog).congr he.symm, rfl⟩
  filter_upwards [hp] with ω hω
  exact mul_pos hk hω

/-- Integrating the initial exterior kernel against its Gaussian heat
measure composes the Green kernel. At duration zero the measure is a Dirac
measure; `lm:Z-grid`, lane B. -/
theorem green_gaussian_left_composition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (s y a t x : ℝ)
    (hsa : s ≤ a) (hat : a < t) :
    ∀ᵐ ω ∂P,
      Integrable (fun z => |normalizedGreen (Z ω) 1 s y a z hsa| *
        greenFunction (Z ω) 1 a z t x hat)
          (gaussianReal y (NNReal.mk (a - s) (sub_nonneg.mpr hsa))) ∧
      greenFunction (Z ω) 1 s y t x (hsa.trans_lt hat) =
        ∫ z, |normalizedGreen (Z ω) 1 s y a z hsa| *
          greenFunction (Z ω) 1 a z t x hat
          ∂gaussianReal y (NNReal.mk (a - s) (sub_nonneg.mpr hsa)) := by
  rcases hsa.lt_or_eq with hsa' | rfl
  · filter_upwards [isRnField_ae_positive Ω P W hW Z hZ,
      isRnField_integral_green_mul_green Ω P W hW Z hZ] with ω hp hck
    obtain ⟨hi, he⟩ := hck s y t x 1 a hsa' hat
    let F : ℝ → ℝ := fun z => |normalizedGreen (Z ω) 1 s y a z hsa| *
      greenFunction (Z ω) 1 a z t x hat
    have hfactor : (fun z => heat (a - s) (z - y) * F z) =
        (fun z => (heat (t - a) (x - z) * Z ω (⟨(a, z, t, x), hat.le⟩, 1)) *
          (heat (a - s) (z - y) * Z ω (⟨(s, y, a, z), hsa⟩, 1))) := by
      funext z
      dsimp only [F, greenFunction, normalizedGreen]
      rw [abs_of_pos (hp s y a z 1 hsa)]
      ring
    have hif : Integrable F (gaussianReal y (NNReal.mk (a - s) (sub_nonneg.mpr hsa))) :=
      (integrable_gaussian_heat_iff (sub_pos.mpr hsa') y F).mpr
        (hi.congr (ae_of_all _ fun z => (congrFun hfactor z).symm))
    refine ⟨hif, ?_⟩
    rw [(integral_gaussian_heat (sub_pos.mpr hsa') y F hif).2, hfactor]
    exact he
  · obtain ⟨_, I, hI, hpt⟩ := hZ
    filter_upwards [(hpt s y s y 1 le_rfl).2.1 rfl] with ω hdiag
    simp only [sub_self, NNReal.mk_zero, gaussianReal_zero_var]
    refine ⟨integrable_dirac (by finiteness), ?_⟩
    rw [integral_dirac]
    change _ = |Z ω (⟨(s, y, s, y), (show s ≤ s from le_rfl)⟩, 1)| * _
    rw [hdiag, abs_one, one_mul]

/-- Integrating the final exterior kernel against its Gaussian heat
measure composes the Green kernel, simultaneously in the intermediate
starting position; `lm:Z-grid`, lane B. -/
theorem green_gaussian_right_composition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (a b t x : ℝ)
    (hab : a < b) (hbt : b ≤ t) :
    ∀ᵐ ω ∂P, ∀ y : ℝ,
      Integrable (fun z => |normalizedGreen (Z ω) 1 b z t x hbt| *
        greenFunction (Z ω) 1 a y b z hab)
          (gaussianReal x (NNReal.mk (t - b) (sub_nonneg.mpr hbt))) ∧
      greenFunction (Z ω) 1 a y t x (hab.trans_le hbt) =
        ∫ z, |normalizedGreen (Z ω) 1 b z t x hbt| *
          greenFunction (Z ω) 1 a y b z hab
          ∂gaussianReal x (NNReal.mk (t - b) (sub_nonneg.mpr hbt)) := by
  rcases hbt.lt_or_eq with hbt' | rfl
  · filter_upwards [isRnField_ae_positive Ω P W hW Z hZ,
      isRnField_integral_green_mul_green Ω P W hW Z hZ] with ω hp hck y
    obtain ⟨hi, he⟩ := hck a y t x 1 b hab hbt'
    let F : ℝ → ℝ := fun z => |normalizedGreen (Z ω) 1 b z t x hbt| *
      greenFunction (Z ω) 1 a y b z hab
    have hfactor : (fun z => heat (t - b) (z - x) * F z) =
        (fun z => (heat (t - b) (x - z) * Z ω (⟨(b, z, t, x), hbt⟩, 1)) *
          (heat (b - a) (z - y) * Z ω (⟨(a, y, b, z), hab.le⟩, 1))) := by
      funext z
      dsimp only [F, greenFunction, normalizedGreen]
      rw [abs_of_pos (hp b z t x 1 hbt), heat_sub_comm (t - b) x z]
      ring
    have hif : Integrable F (gaussianReal x (NNReal.mk (t - b) (sub_nonneg.mpr hbt))) :=
      (integrable_gaussian_heat_iff (sub_pos.mpr hbt') x F).mpr
        (hi.congr (ae_of_all _ fun z => (congrFun hfactor z).symm))
    refine ⟨hif, ?_⟩
    rw [(integral_gaussian_heat (sub_pos.mpr hbt') x F hif).2, hfactor]
    exact he
  · obtain ⟨_, I, hI, hpt⟩ := hZ
    filter_upwards [(hpt b x b x 1 le_rfl).2.1 rfl] with ω hdiag y
    simp only [sub_self, NNReal.mk_zero, gaussianReal_zero_var]
    refine ⟨integrable_dirac (by finiteness), ?_⟩
    rw [integral_dirac]
    change _ = |Z ω (⟨(b, x, b, x), (show b ≤ b from le_rfl)⟩, 1)| * _
    rw [hdiag, abs_one, one_mul]

/-- Two Gaussian exterior integrations recover the full CDRP partition.
The independent middle slab is reinserted into the heat replacement;
`lm:Z-grid`, lane B. -/
theorem green_two_cut_gaussian_composition {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (s y a b t x : ℝ)
    (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) :
    let μ := (gaussianReal y (NNReal.mk (a - s) (sub_nonneg.mpr hsa))).prod
      (gaussianReal x (NNReal.mk (t - b) (sub_nonneg.mpr hbt)))
    let w := fun (ω : Ω) (z : ℝ × ℝ) =>
      |normalizedGreen (Z ω) 1 s y a z.1 hsa| *
        |normalizedGreen (Z ω) 1 b z.2 t x hbt| * heat (b - a) (z.2 - z.1)
    let f := fun (ω : Ω) (z : ℝ × ℝ) => |normalizedGreen (Z ω) 1 a z.1 b z.2 hab.le|
    Integrable (fun q : Ω × (ℝ × ℝ) => w q.1 q.2 * f q.1 q.2) (P.prod μ) ∧
      ∀ᵐ ω ∂P, greenFunction (Z ω) 1 s y t x (hsa.trans_lt (hab.trans_le hbt)) =
        ∫ z, w ω z * f ω z ∂μ := by
  intro μ w f
  let G := noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a) ⊔
    noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)
  let B := @noiseSigma Ω mΩ P W a b (EReal.coe_lt_coe_iff.mpr hab)
  let : MeasurableSpace Ω := mΩ
  have hG : G ≤ mΩ := sup_le (noiseSigma_le P W hW.1 _ _ _) (noiseSigma_le P W hW.1 _ _ _)
  have hB : B ≤ mΩ := noiseSigma_le P W hW.1 _ _ _
  obtain ⟨hw, hiw, _⟩ := green_heat_replacement_weight P W hW Z hZ s y a b t x hsa hab hbt
  have hf : Measurable[B.prod inferInstance] (Function.uncurry f) :=
    measurable_normalizedGreen_spatial P W Z hZ a b hab.le Prod.fst Prod.snd
      continuous_fst continuous_snd (nullSigmaAlgebra_le_noiseSigma P W _ _ _)
      (fun _ => le_rfl)
  have hw0 (ω : Ω) (z : ℝ × ℝ) : 0 ≤ w ω z :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (HeatKernel.heat_nonneg _ _)
  have hif (z : ℝ × ℝ) := integrable_abs_normalizedGreen_mean_one P W hW Z hZ a z.1 b z.2 hab.le
  have hi := (integrable_independent_mixture P μ hG hB
    (indep_noiseSigma_exterior P W hW a b hab) w f 1 hw hf hw0
      (fun _ _ => abs_nonneg _) hiw (fun z => (hif z).1) (fun z => (hif z).2.le)).1
  refine ⟨hi, ?_⟩
  filter_upwards [hi.prod_right_ae, isRnField_ae_positive Ω P W hW Z hZ,
    green_gaussian_left_composition P W hW Z hZ s y a t x hsa (hab.trans_le hbt),
    green_gaussian_right_composition P W hW Z hZ a b t x hab hbt] with ω hiω hp hl hr
  rw [integral_prod _ hiω]
  rw [hl.2]
  apply integral_congr_ae
  filter_upwards with z
  have hfactor : (fun q : ℝ => w ω (z, q) * f ω (z, q)) =
      fun q => |normalizedGreen (Z ω) 1 s y a z hsa| *
        (|normalizedGreen (Z ω) 1 b q t x hbt| * greenFunction (Z ω) 1 a z b q hab) := by
    funext q
    dsimp only [w, f, greenFunction, normalizedGreen]
    rw [abs_of_pos (hp a z b q 1 hab.le)]
    ring
  rw [hfactor, integral_const_mul, ← (hr z).2]

/-- Short CDRP slabs have a uniform inverse absolute first moment, as
needed after conditioning the heat-replacement mixture; `lm:Z-grid`, lane B. -/
theorem short_slab_abs_inverse_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a y b x : ℝ) (hab : a < b), b - a ≤ 1 →
      Integrable (fun ω => |normalizedGreen (Z ω) 1 a y b x hab.le|⁻¹) P ∧
        (∫ ω, |normalizedGreen (Z ω) 1 a y b x hab.le|⁻¹ ∂P) ≤ K := by
  obtain ⟨K, hK, hb⟩ := isRnField_short_slab_log_exponential_moment P W hW Z hZ
  refine ⟨K, hK, ?_⟩
  intro a y b x hab hshort
  obtain ⟨he, hbound⟩ := hb a y b x hab hshort
  have hi := isRnField_integrable_negative_power P W hW Z hZ 1 one_pos a y b x 1 hab
  simp only [Real.rpow_neg_one] at hi
  have hiabs : Integrable (fun ω => |normalizedGreen (Z ω) 1 a y b x hab.le|⁻¹) P := by
    simpa only [abs_inv, normalizedGreen] using hi.abs
  refine ⟨hiabs, (integral_mono_ae hiabs he ?_).trans hbound⟩
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ] with ω hp
  have hpos : 0 < normalizedGreen (Z ω) 1 a y b x hab.le := hp _ _ _ _ _ _
  calc
    _ = Real.exp (-Real.log (normalizedGreen (Z ω) 1 a y b x hab.le)) := by
      rw [abs_of_pos hpos, Real.exp_neg, Real.exp_log hpos]
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_abs _)

/-- Replacing any short slab by its heat kernel gives a positive finite
exterior-measurable partition with a uniform conditional exponential log
error. Its logarithm is integrable; `lm:Z-grid`, lane B, step 2. -/
theorem green_heat_replacement_slab {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s y a b t x : ℝ) (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t),
      b - a ≤ 1 → ∃ H : Ω → ℝ,
        Measurable[noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a) ⊔
          noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)] H ∧
        (∀ᵐ ω ∂P, 0 < H ω) ∧ Integrable (fun ω => Real.log (H ω)) P ∧
        Integrable (fun ω => Real.exp |Real.log (greenFunction (Z ω) 1 s y t x
          (hsa.trans_lt (hab.trans_le hbt))) - Real.log (H ω)|) P ∧
        ∀ᵐ ω ∂P, P[fun η => Real.exp |Real.log (greenFunction (Z η) 1 s y t x
          (hsa.trans_lt (hab.trans_le hbt))) - Real.log (H η)| |
          noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a) ⊔
          noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)] ω ≤ K := by
  obtain ⟨C, hC, hCbound⟩ := short_slab_abs_inverse_moment P W hW Z hZ
  refine ⟨1 + C, by positivity, ?_⟩
  intro s y a b t x hsa hab hbt hshort
  let μ := (gaussianReal y (NNReal.mk (a - s) (sub_nonneg.mpr hsa))).prod
    (gaussianReal x (NNReal.mk (t - b) (sub_nonneg.mpr hbt)))
  let w : Ω → (ℝ × ℝ) → ℝ := fun ω z =>
    |normalizedGreen (Z ω) 1 s y a z.1 hsa| *
      |normalizedGreen (Z ω) 1 b z.2 t x hbt| * heat (b - a) (z.2 - z.1)
  let f : Ω → (ℝ × ℝ) → ℝ := fun ω z => |normalizedGreen (Z ω) 1 a z.1 b z.2 hab.le|
  let H : Ω → ℝ := fun ω => ∫ z, w ω z ∂μ
  let v : Ω → (ℝ × ℝ) → ℝ := fun ω z => w ω z / H ω
  let G := noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a) ⊔
    noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)
  let B := @noiseSigma Ω mΩ P W a b (EReal.coe_lt_coe_iff.mpr hab)
  let : MeasurableSpace Ω := mΩ
  have hG : G ≤ mΩ := sup_le (noiseSigma_le P W hW.1 _ _ _) (noiseSigma_le P W hW.1 _ _ _)
  have hB : B ≤ mΩ := noiseSigma_le P W hW.1 _ _ _
  obtain ⟨hw, hiw, hposw⟩ := green_heat_replacement_weight P W hW Z hZ s y a b t x hsa hab hbt
  have hw0 (ω : Ω) (z : ℝ × ℝ) : 0 ≤ w ω z :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (HeatKernel.heat_nonneg _ _)
  have hposH : ∀ᵐ ω ∂P, 0 < H ω := by
    filter_upwards [hiw.prod_right_ae, hposw] with ω hiω hpω
    apply (integral_pos_iff_support_of_nonneg (hw0 ω) hiω).mpr
    have hsupp : Function.support (w ω) = Set.univ := by
      ext z
      exact iff_of_true (hpω z).ne' (Set.mem_univ z)
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hmH : Measurable[G] H := by
    let : MeasurableSpace Ω := G
    exact hw.stronglyMeasurable.integral_prod_right.measurable
  obtain ⟨hv, hiv, hprob⟩ := integrable_normalized_mixture_weight P μ hG w hw hw0 hiw hposH
  have hf : Measurable[B.prod inferInstance] (Function.uncurry f) :=
    measurable_normalizedGreen_spatial P W Z hZ a b hab.le Prod.fst Prod.snd
      continuous_fst continuous_snd (nullSigmaAlgebra_le_noiseSigma P W _ _ _) (fun _ => le_rfl)
  have hif (z : ℝ × ℝ) := integrable_abs_normalizedGreen_mean_one P W hW Z hZ a z.1 b z.2 hab.le
  have hifi (z : ℝ × ℝ) := hCbound a z.1 b z.2 hab hshort
  obtain ⟨_, he, hb⟩ := condExp_exp_abs_log_independent_mixture P μ hG hB
    (indep_noiseSigma_exterior P W hW a b hab) v f 1 C hv hf
    (fun ω z => div_nonneg (hw0 ω z) (integral_nonneg (hw0 ω))) (fun _ _ => abs_nonneg _)
    ((isRnField_ae_positive Ω P W hW Z hZ).mono fun _ hp z => abs_pos.mpr (hp _ _ _ _ _ _).ne')
    hiv hprob (fun z => (hif z).1) (fun z => (hifi z).1)
    (fun z => (hif z).2.le) (fun z => (hifi z).2)
  have hfull := (green_two_cut_gaussian_composition P W hW Z hZ s y a b t x hsa hab hbt).2
  let p : ↥strictTimeOrderedQuadruples := ⟨(s, y, t, x), hsa.trans_lt (hab.trans_le hbt)⟩
  have hmean := green_log_mean_value_integral P W hW Z hZ p
  have herr : (fun ω => Real.exp |Real.log (∫ z, v ω z * f ω z ∂μ)|) =ᵐ[P]
      fun ω => Real.exp |Real.log (greenFunction (Z ω) 1 s y t x
        (hsa.trans_lt (hab.trans_le hbt))) - Real.log (H ω)| := by
    filter_upwards [hfull, hposH, hmean.1] with ω hfullω hHω hZω
    have heq : (∫ z, v ω z * f ω z ∂μ) =
        greenFunction (Z ω) 1 s y t x (hsa.trans_lt (hab.trans_le hbt)) / H ω := by
      rw [hfullω, ← integral_div]
      apply integral_congr_ae
      filter_upwards with z
      dsimp only [v]
      ring
    rw [heq, Real.log_div hZω.ne' hHω.ne']
  have he' := he.congr herr
  have hierror : Integrable (fun ω => Real.log (greenFunction (Z ω) 1 s y t x
      (hsa.trans_lt (hab.trans_le hbt))) - Real.log (H ω)) P := by
    refine he'.mono' (hmean.2.1.aestronglyMeasurable.sub
      (hmH.mono hG le_rfl).log.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    linarith only [Real.add_one_le_exp |Real.log (greenFunction (Z ω) 1 s y t x
      (hsa.trans_lt (hab.trans_le hbt))) - Real.log (H ω)|]
  have hilog : Integrable (fun ω => Real.log (H ω)) P := by
    refine (hmean.2.1.sub hierror).congr (ae_of_all _ fun ω => ?_)
    exact sub_sub_cancel _ _
  exact ⟨H, hmH, hposH, hilog, he', (condExp_congr_ae herr.symm).le.trans hb⟩

end GreensCDRP

end
