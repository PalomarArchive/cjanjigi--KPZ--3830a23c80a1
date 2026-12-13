module

public import GreensCDRP.KM.GreenHeatReplacementAux2
public import GreensCDRP.Polymer.InteriorGreenTest
import GreensCDRP.Continuity.RnQuadraticGrowth
import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal

namespace KPZErgodicity

/-- Endpoint rectangle for the earlier connector in `thm:Z-cont`. -/
abbrev GreenEarlyEndpoints (a m : ℝ) :=
  ↥(Icc (a - 1/2) (a - 1/4) ×ˢ Icc m (m+1))

/-- Endpoint rectangle for the later connector in `thm:Z-cont`. -/
abbrev GreenLateEndpoints (b m : ℝ) :=
  ↥(Icc (b + 1/4) (b + 1/2) ×ˢ Icc m (m+1))

/-- The early endpoint rectangle has strictly positive connector duration (`thm:Z-cont`). -/
theorem green_early_lt (a m : ℝ) (p : GreenEarlyEndpoints a m) : p.1.1 < a := by
  have h := p.2.1.2
  linarith

/-- The late endpoint rectangle has strictly positive connector duration (`thm:Z-cont`). -/
theorem green_late_lt (b m : ℝ) (p : GreenLateEndpoints b m) : b < p.1.1 := by
  have h := p.2.1.1
  linarith

/-- The nonnegative part of the physical early connector, maximized over the
rectangle in `thm:Z-cont`. -/
noncomputable def greenEarlySup {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω)
    (a m : ℝ) (ω : Ω) (u : ℝ) : ℝ≥0∞ :=
  ⨆ p : GreenEarlyEndpoints a m,
    ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 p.1.1 p.1.2 a u
      (green_early_lt a m p))

/-- The nonnegative part of the physical late connector, maximized over the
rectangle in `thm:Z-cont`. -/
noncomputable def greenLateSup {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω)
    (b m : ℝ) (ω : Ω) (w : ℝ) : ℝ≥0∞ :=
  ⨆ p : GreenLateEndpoints b m,
    ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b w p.1.1 p.1.2
      (green_late_lt b m p))

/-- The early CDRP connector supremum is jointly measurable in the past noise
and the spatial endpoint; this uses `GreensCDRP.measurable_normalizedGreen_of_containment`
and `GreensCDRP.continuous_greenFunction_strict_parameters` in `thm:Z-cont`. -/
theorem measurable_greenEarlySup
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (a m : ℝ) :
    Measurable[(GreensCDRP.noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a)).prod
      inferInstance] (fun q : Ω × ℝ => greenEarlySup Z a m q.1 q.2) := by
  let A := GreensCDRP.noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a)
  let : MeasurableSpace Ω := A
  let F : GreenEarlyEndpoints a m → Ω × ℝ → ℝ≥0∞ := fun p q =>
    ENNReal.ofReal (GreensCDRP.greenFunction (Z q.1) 1 p.1.1 p.1.2 a q.2
      (green_early_lt a m p))
  change Measurable (fun q => ⨆ p, F p q)
  -- A lower-semicontinuous supremum over the endpoint rectangle is measurable.
  simp only [← iSup_apply]
  apply measurable_iSup_of_lowerSemicontinuous (f := F)
  · intro p
    -- A fixed endpoint is past-noise measurable and continuous in u.
    have hfixed (u : ℝ) : Measurable[A] (fun ω =>
        GreensCDRP.greenFunction (Z ω) 1 p.1.1 p.1.2 a u (green_early_lt a m p)) := by
      have hz := @GreensCDRP.measurable_normalizedGreen_of_containment Ω A mΩ P W Z hZ
        p.1.1 p.1.2 a u (green_early_lt a m p).le
        (@GreensCDRP.nullSigmaAlgebra_le_noiseSigma Ω mΩ P W _ _ _)
        (fun h => @GreensCDRP.noiseSigma_mono Ω mΩ P W _ _ _ _ _ _ bot_le le_rfl)
      exact measurable_const.mul hz
    have hc (ω : Ω) : Continuous (fun u : ℝ =>
        GreensCDRP.greenFunction (Z ω) 1 p.1.1 p.1.2 a u (green_early_lt a m p)) := by
      exact (GreensCDRP.continuous_greenFunction_strict_parameters (Z ω)).comp
        (show Continuous (fun u : ℝ =>
          (⟨(1, p.1.1, p.1.2, a, u), green_early_lt a m p⟩ :
            {v : ℝ × ℝ × ℝ × ℝ × ℝ // v.2.1 < v.2.2.2.1})) from
          Continuous.subtype_mk (by fun_prop) _)
    have hm : Measurable (fun q : ℝ × Ω =>
        GreensCDRP.greenFunction (Z q.2) 1 p.1.1 p.1.2 a q.1 (green_early_lt a m p)) :=
      measurable_uncurry_of_continuous_of_measurable hc hfixed
    change Measurable (fun q : Ω × ℝ => ENNReal.ofReal
      (GreensCDRP.greenFunction (Z q.1) 1 p.1.1 p.1.2 a q.2 (green_early_lt a m p)))
    exact (hm.comp measurable_swap).ennreal_ofReal
  · intro q
    -- Strict parameter continuity gives continuity across the rectangle.
    apply (ENNReal.continuous_ofReal.comp ?_).lowerSemicontinuous
    exact (GreensCDRP.continuous_greenFunction_strict_parameters (Z q.1)).comp
      (show Continuous (fun p : GreenEarlyEndpoints a m =>
        (⟨(1, p.1.1, p.1.2, a, q.2), green_early_lt a m p⟩ :
          {v : ℝ × ℝ × ℝ × ℝ × ℝ // v.2.1 < v.2.2.2.1})) from
        Continuous.subtype_mk (by fun_prop) _)

/-- The late CDRP connector supremum is jointly measurable in the future noise
and spatial endpoint, by `GreensCDRP.measurable_normalizedGreen_of_containment`
and `GreensCDRP.continuous_greenFunction_strict_parameters` in `thm:Z-cont`. -/
theorem measurable_greenLateSup
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (b m : ℝ) :
    Measurable[(GreensCDRP.noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)).prod
      inferInstance] (fun q : Ω × ℝ => greenLateSup Z b m q.1 q.2) := by
  let A := GreensCDRP.noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)
  let : MeasurableSpace Ω := A
  let F : GreenLateEndpoints b m → Ω × ℝ → ℝ≥0∞ := fun p q =>
    ENNReal.ofReal (GreensCDRP.greenFunction (Z q.1) 1 b q.2 p.1.1 p.1.2
      (green_late_lt b m p))
  change Measurable (fun q => ⨆ p, F p q)
  -- A lower-semicontinuous supremum over the endpoint rectangle is measurable.
  simp only [← iSup_apply]
  apply measurable_iSup_of_lowerSemicontinuous (f := F)
  · intro p
    -- A fixed endpoint is future-noise measurable and continuous in w.
    have hfixed (w : ℝ) : Measurable[A] (fun ω =>
        GreensCDRP.greenFunction (Z ω) 1 b w p.1.1 p.1.2 (green_late_lt b m p)) := by
      have hz := @GreensCDRP.measurable_normalizedGreen_of_containment Ω A mΩ P W Z hZ
        b w p.1.1 p.1.2 (green_late_lt b m p).le
        (@GreensCDRP.nullSigmaAlgebra_le_noiseSigma Ω mΩ P W _ _ _)
        (fun h => @GreensCDRP.noiseSigma_mono Ω mΩ P W _ _ _ _ _ _ le_rfl le_top)
      exact measurable_const.mul hz
    have hc (ω : Ω) : Continuous (fun w : ℝ =>
        GreensCDRP.greenFunction (Z ω) 1 b w p.1.1 p.1.2 (green_late_lt b m p)) := by
      exact (GreensCDRP.continuous_greenFunction_strict_parameters (Z ω)).comp
        (show Continuous (fun w : ℝ =>
          (⟨(1, b, w, p.1.1, p.1.2), green_late_lt b m p⟩ :
            {v : ℝ × ℝ × ℝ × ℝ × ℝ // v.2.1 < v.2.2.2.1})) from
          Continuous.subtype_mk (by fun_prop) _)
    have hm : Measurable (fun q : ℝ × Ω =>
        GreensCDRP.greenFunction (Z q.2) 1 b q.1 p.1.1 p.1.2 (green_late_lt b m p)) :=
      measurable_uncurry_of_continuous_of_measurable hc hfixed
    change Measurable (fun q : Ω × ℝ => ENNReal.ofReal
      (GreensCDRP.greenFunction (Z q.1) 1 b q.2 p.1.1 p.1.2 (green_late_lt b m p)))
    exact (hm.comp measurable_swap).ennreal_ofReal
  · intro q
    -- Strict parameter continuity gives continuity across the rectangle.
    apply (ENNReal.continuous_ofReal.comp ?_).lowerSemicontinuous
    exact (GreensCDRP.continuous_greenFunction_strict_parameters (Z q.1)).comp
      (show Continuous (fun p : GreenLateEndpoints b m =>
        (⟨(1, b, q.2, p.1.1, p.1.2), green_late_lt b m p⟩ :
          {v : ℝ × ℝ × ℝ × ℝ × ℝ // v.2.1 < v.2.2.2.1})) from
        Continuous.subtype_mk (by fun_prop) _)

/-- The early connector supremum is jointly measurable for the ambient sample
space, by enlarging the past-noise measurability in `thm:Z-cont`. -/
theorem measurable_greenEarlySup_ambient
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (a m : ℝ) :
    Measurable[(inferInstance : MeasurableSpace Ω).prod inferInstance]
      (fun q : Ω × ℝ => greenEarlySup Z a m q.1 q.2) := by
  have hBand := GreensCDRP.noiseSigma_le P W hW.1 ⊥ (a : EReal)
    (EReal.bot_lt_coe a)
  exact (measurable_greenEarlySup P W Z hZ a m).mono
    (sup_le_sup (MeasurableSpace.comap_mono hBand) le_rfl) le_rfl

/-- The late connector supremum is jointly measurable for the ambient sample
space, by enlarging the future-noise measurability in `thm:Z-cont`. -/
theorem measurable_greenLateSup_ambient
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (b m : ℝ) :
    Measurable[(inferInstance : MeasurableSpace Ω).prod inferInstance]
      (fun q : Ω × ℝ => greenLateSup Z b m q.1 q.2) := by
  have hBand := GreensCDRP.noiseSigma_le P W hW.1 (b : EReal) ⊤
    (EReal.coe_lt_top b)
  exact (measurable_greenLateSup P W Z hZ b m).mono
    (sup_le_sup (MeasurableSpace.comap_mono hBand) le_rfl) le_rfl

/-- The two exterior CDRP noise bands in `thm:Z-cont` are independent; this
specializes `GreensCDRP.indep_noiseSigma_noiseSigma_top` by band monotonicity. -/
theorem green_exterior_noise_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (a b : ℝ) (hab : a < b) :
    Indep (GreensCDRP.noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a))
      (GreensCDRP.noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)) P := by
  -- The future after b is contained in the future after a.
  exact indep_of_indep_of_le_right
    (GreensCDRP.indep_noiseSigma_noiseSigma_top P W hW ⊥ a (EReal.bot_lt_coe a))
    (GreensCDRP.noiseSigma_mono P W _ _ (EReal.coe_le_coe_iff.mpr hab.le) le_rfl)

/-- The physical CDRP kernel has heat-kernel first moment. This is the middle
slab heat replacement in `thm:Z-cont`, using
`GreensCDRP.isRnField_integrable_and_integral_eq_one`. -/
theorem green_middle_lintegral_eq_heat
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (a u b w : ℝ) (hab : a < b) :
    (∫⁻ ω, ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a u b w hab) ∂P) =
      ENNReal.ofReal (GreensCDRP.heat (b-a) (w-u)) := by
  -- The normalized kernel has first moment one, and the heat factor is fixed.
  obtain ⟨hi, he⟩ := GreensCDRP.isRnField_integrable_and_integral_eq_one
    P W hW Z hZ a u b w 1 hab
  have hg : Integrable (fun ω => GreensCDRP.greenFunction (Z ω) 1 a u b w hab) P := by
    simpa only [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen] using
      hi.const_mul (GreensCDRP.heat (b-a) (w-u))
  -- Positivity on the common event permits conversion to a nonnegative integral.
  have hp : ∀ᵐ ω ∂P, 0 ≤ GreensCDRP.greenFunction (Z ω) 1 a u b w hab := by
    filter_upwards [GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ] with ω hω
    exact mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _).le
      (hω a u b w 1 hab.le).le
  rw [← ofReal_integral_eq_lintegral_ofReal hg hp]
  simp only [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, integral_const_mul, he,
    mul_one]

-- Separate the exterior product from the middle, then separate its factors.
private theorem lintegral_three_bands {Ω : Type*} {mΩ L M R : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (f g h : Ω → ℝ≥0∞)
    (hL : L ≤ mΩ) (hM : M ≤ mΩ) (hR : R ≤ mΩ)
    (hf : Measurable[L] f) (hg : Measurable[M] g) (hh : Measurable[R] h)
    (hLR : Indep L R P) (hLMR : Indep (L ⊔ R) M P) :
    (∫⁻ ω, (f ω * h ω) * g ω ∂P) =
      ((∫⁻ ω, f ω ∂P) * (∫⁻ ω, h ω ∂P)) * ∫⁻ ω, g ω ∂P := by
  have hfh : Measurable[L ⊔ R] (fun ω => f ω * h ω) :=
    (hf.mono le_sup_left le_rfl).mul (hh.mono le_sup_right le_rfl)
  -- The two independence equalities apply to measurable nonnegative factors.
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (sup_le hL hR) hM hLMR hfh hg,
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hL hR hLR hf hh]

/-- Each early physical CDRP connector is bounded by its supremum from
`thm:Z-cont`. -/
theorem green_early_le_sup {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω)
    (a m : ℝ) (ω : Ω) (u : ℝ) (p : GreenEarlyEndpoints a m) :
    ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 p.1.1 p.1.2 a u
      (green_early_lt a m p)) ≤ greenEarlySup Z a m ω u := by
  exact le_iSup (fun p : GreenEarlyEndpoints a m =>
    ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 p.1.1 p.1.2 a u
      (green_early_lt a m p))) p

/-- Each late physical CDRP connector is bounded by its supremum from
`thm:Z-cont`. -/
theorem green_late_le_sup {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω)
    (b m : ℝ) (ω : Ω) (w : ℝ) (p : GreenLateEndpoints b m) :
    ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b w p.1.1 p.1.2
      (green_late_lt b m p)) ≤ greenLateSup Z b m ω w := by
  exact le_iSup (fun p : GreenLateEndpoints b m =>
    ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b w p.1.1 p.1.2
      (green_late_lt b m p))) p

-- A middle kernel evaluation belongs to its own noise band.
private theorem measurable_green_middle {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (a u b w : ℝ) (hab : a < b) :
    Measurable[GreensCDRP.noiseSigma P W a b (EReal.coe_lt_coe_iff.mpr hab)]
      (fun ω => ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a u b w hab)) := by
  have hz := GreensCDRP.measurable_normalizedGreen_of_containment
    (G := GreensCDRP.noiseSigma P W a b (EReal.coe_lt_coe_iff.mpr hab)) P W Z hZ
    a u b w hab.le (GreensCDRP.nullSigmaAlgebra_le_noiseSigma P W _ _ _) (fun _ => le_rfl)
  exact (measurable_const.mul hz).ennreal_ofReal

-- Fixing the real coordinate of a jointly measurable function is measurable.
private theorem measurable_fixed_section {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω × ℝ → ℝ≥0∞) (hf : Measurable f) (u : ℝ) :
    Measurable (fun ω => f (ω, u)) := by
  exact hf.comp (measurable_id.prodMk measurable_const)

-- Taking a fixed spatial section preserves the early band measurability.
private theorem measurable_green_early_section {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (a m u : ℝ) :
    Measurable[GreensCDRP.noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a)]
      (fun ω => greenEarlySup Z a m ω u) := by
  let A := GreensCDRP.noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a)
  let : MeasurableSpace Ω := A
  have hm : Measurable[A.prod inferInstance] (fun q : Ω × ℝ => greenEarlySup Z a m q.1 q.2) :=
    @measurable_greenEarlySup Ω mΩ P W Z hZ a m
  exact @measurable_fixed_section Ω A _ hm u

-- Taking a fixed spatial section preserves the late band measurability.
private theorem measurable_green_late_section {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (b m w : ℝ) :
    Measurable[GreensCDRP.noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)]
      (fun ω => greenLateSup Z b m ω w) := by
  let A := GreensCDRP.noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)
  let : MeasurableSpace Ω := A
  have hm : Measurable[A.prod inferInstance] (fun q : Ω × ℝ => greenLateSup Z b m q.1 q.2) :=
    @measurable_greenLateSup Ω mΩ P W Z hZ b m
  exact @measurable_fixed_section Ω A _ hm w

-- Specialize the three-band factorization before simplifying the middle mean.
private theorem green_exterior_slab_lintegral_factorization
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (a b m m' u w : ℝ) (hab : a < b) :
    (∫⁻ ω, (greenEarlySup Z a m ω u * greenLateSup Z b m' ω w) *
      ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a u b w hab) ∂P) =
      (∫⁻ ω, greenEarlySup Z a m ω u ∂P) *
      (∫⁻ ω, greenLateSup Z b m' ω w ∂P) *
      (∫⁻ ω, ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a u b w hab) ∂P) := by
  let L := GreensCDRP.noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a)
  let M := @GreensCDRP.noiseSigma Ω mΩ P W (a : EReal) (b : EReal)
    (EReal.coe_lt_coe_iff.mpr hab)
  let R := @GreensCDRP.noiseSigma Ω mΩ P W (b : EReal) ⊤ (EReal.coe_lt_top b)
  let : MeasurableSpace Ω := mΩ
  -- Sections of the joint connector maps lie in their respective bands.
  have hf : Measurable[L] (fun ω => greenEarlySup Z a m ω u) :=
    measurable_green_early_section P W Z hZ a m u
  have hh : Measurable[R] (fun ω => greenLateSup Z b m' ω w) :=
    measurable_green_late_section P W Z hZ b m' w
  have hg : Measurable[M] (fun ω =>
      ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a u b w hab)) :=
    measurable_green_middle P W Z hZ a u b w hab
  -- Apply independence to the named three functions and their bands.
  exact @lintegral_three_bands Ω mΩ L M R P
    (fun ω => greenEarlySup Z a m ω u)
    (fun ω => ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a u b w hab))
    (fun ω => greenLateSup Z b m' ω w)
    (GreensCDRP.noiseSigma_le P W hW.1 _ _ _)
    (GreensCDRP.noiseSigma_le P W hW.1 _ _ _)
    (GreensCDRP.noiseSigma_le P W hW.1 _ _ _)
    hf hg hh (green_exterior_noise_independent P W hW a b hab)
    (GreensCDRP.indep_noiseSigma_exterior P W hW a b hab)

/-- The three CDRP slab factors in `thm:Z-cont` have a product expectation,
with the middle mean replaced by the heat kernel; this uses
`GreensCDRP.indep_noiseSigma_exterior` and `green_middle_lintegral_eq_heat`. -/
theorem green_exterior_slab_expectation_factorization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (a b m m' u w : ℝ) (hab : a < b) :
    (∫⁻ ω, (greenEarlySup Z a m ω u * greenLateSup Z b m' ω w) *
      ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a u b w hab) ∂P) =
      (∫⁻ ω, greenEarlySup Z a m ω u ∂P) *
      (∫⁻ ω, greenLateSup Z b m' ω w ∂P) *
      ENNReal.ofReal (GreensCDRP.heat (b-a) (w-u)) := by
  -- Independence factors the expectation; the middle first moment is heat.
  rw [green_exterior_slab_lintegral_factorization P W hW Z hZ a b m m' u w hab,
    green_middle_lintegral_eq_heat P W hW Z hZ a u b w hab]


end KPZErgodicity

end
