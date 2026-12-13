module

public import PathLaws.LastPassage.BrownianGeneralOnePointTail
public import PathLaws.Brownian.MaximalTailAux
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Integration of the Brownian bulk tail (DOV `T:top-bd`, route Step 4). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- A three-halves tail controls the first absolute moment by its integrated
majorant, the layer-cake step of the Brownian tail route Step 4. -/
theorem integrable_of_three_halves_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : AEMeasurable f μ) (hf0 : ∀ ω, 0 ≤ f ω)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (htail : ∀ m : ℝ, 0 ≤ m → μ.real {ω | m ≤ f ω} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) :
    Integrable f μ ∧
      IntegrableOn (fun m : ℝ => K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) (Ioi 0) ∧
      (∫ ω, f ω ∂μ) ≤
      ∫ m in Ioi 0, K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  -- Integrate the universal three-halves majorant.
  have hi : IntegrableOn (fun m : ℝ => K * Real.exp (-c * m ^ ((3 : ℝ) / 2)))
      (Ioi 0) := by
    change Integrable (fun m : ℝ => K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) (volume.restrict (Ioi 0))
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (3 : ℝ) / 2) (s := 0) (b := c) (by norm_num) (by norm_num) hc
    simpa only [Real.rpow_zero, one_mul] using h.const_mul K
  -- Layer cake transfers the real tail estimate to an ENNReal integral.
  have hlin : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤
      ∫⁻ m in Ioi 0, ENNReal.ofReal (K * Real.exp (-c * m ^ ((3 : ℝ) / 2))) := by
    rw [lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall hf0) hf]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with m hm
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail m hm.le)
  have hfinite : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) < ∞ :=
    lt_of_le_of_lt hlin ((hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun m => mul_nonneg hK.le (Real.exp_nonneg _)))).1 hi.2)
  have hfi : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)).2 hfinite⟩
  refine ⟨hfi, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0),
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun m => mul_nonneg hK.le (Real.exp_nonneg _)))] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun m =>
    mul_nonneg hK.le (Real.exp_nonneg _))).1 hlin

/-- The Brownian bulk is integrable and its mean deviation from the shape is
uniformly bounded at the fluctuation scale (DOV `T:top-bd`, route Step 4). -/
theorem brownian_bulk_mean_deviation :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ+) (t : ℝ≥0), 0 < t →
      ∀ (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
      Integrable (fun g => shortExitBulkValue n 0 t zero_le g) (rectangleBrownianInputLaw n P) ∧
      Integrable (fun g => |shortExitBulkValue n 0 t zero_le g -
        2 * Real.sqrt ((n.val : ℝ) * (t : ℝ))|) (rectangleBrownianInputLaw n P) ∧
      (∫ g, |shortExitBulkValue n 0 t zero_le g -
        2 * Real.sqrt ((n.val : ℝ) * (t : ℝ))| ∂(rectangleBrownianInputLaw n P)) ≤
      C * (Real.sqrt (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 6)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_bulk_general_one_point_tail
  let A := ∫ m in Ioi (0 : ℝ), K * Real.exp (-c * m ^ ((3 : ℝ) / 2))
  have hA : 0 ≤ A := integral_nonneg fun _ => mul_nonneg hK.le (Real.exp_nonneg _)
  refine ⟨A + 1, by linarith, ?_⟩
  intro n t ht P _ hB hind
  let μ := rectangleBrownianInputLaw n P
  let s := Real.sqrt (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 6)
  let b := 2 * Real.sqrt ((n.val : ℝ) * (t : ℝ))
  let X := fun g => shortExitBulkValue n 0 t zero_le g
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have hs : 0 < s := by
    dsimp [s]
    exact mul_pos (Real.sqrt_pos.mpr ht) (Real.rpow_pos_of_pos (by exact_mod_cast n.pos) _)
  -- Normalize by the strictly positive fluctuation scale.
  let f := fun g => |X g - b| / s
  have hf : AEMeasurable f μ := by
    exact (((continuous_abs.measurable.comp ((measurable_shortExitBulkValue n 0 t zero_le).sub measurable_const)).div_const s)).aemeasurable
  have hf0 : ∀ g, 0 ≤ f g := fun g => div_nonneg (abs_nonneg _) hs.le
  have hftail (m : ℝ) (hm : 0 ≤ m) : μ.real {g | m ≤ f g} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
    have h := htail n t ht P hB hind m hm
    convert h using 1
    congr 1
    ext g
    change (m ≤ |X g - b| / s) ↔ m * s ≤ |X g - b|
    exact le_div_iff₀ hs
  obtain ⟨hfi, _, hbound⟩ := integrable_of_three_halves_tail μ f hf hf0 K c hK hc hftail
  have habs : Integrable (fun g => |X g - b|) μ := by
    convert hfi.const_mul s using 1
    funext g
    dsimp [f]
    field_simp
  have hdiff : Integrable (fun g => X g - b) μ := by
    apply (integrable_norm_iff ((measurable_shortExitBulkValue n 0 t zero_le).sub measurable_const).aestronglyMeasurable).1
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using habs
  have hX : Integrable X μ := by
    convert hdiff.add (integrable_const b) using 1
    funext g
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  refine ⟨hX, habs, ?_⟩
  have he : (∫ g, |X g - b| ∂μ) = s * ∫ g, f g ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext g
    dsimp [f]
    field_simp
  change (∫ g, |X g - b| ∂μ) ≤ (A + 1) * s
  rw [he]
  have : (∫ g, f g ∂μ) ≤ A := hbound
  nlinarith only [this, hs]

/-- The Brownian bulk has a uniform three-halves tail around its mean
(DOV `T:top-bd`, route Step 4). -/
theorem brownian_bulk_mean_centered_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (n : ℕ+) (t : ℝ≥0), 0 < t →
      ∀ (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
      Integrable (fun g => shortExitBulkValue n 0 t zero_le g) (rectangleBrownianInputLaw n P) ∧
      ∀ m : ℝ, 0 ≤ m →
      (rectangleBrownianInputLaw n P).real
        {g | m * (Real.sqrt (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
          |shortExitBulkValue n 0 t zero_le g -
            ∫ h, shortExitBulkValue n 0 t zero_le h ∂(rectangleBrownianInputLaw n P)|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C, hC, hmean⟩ := brownian_bulk_mean_deviation
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_bulk_general_one_point_tail
  let d : ℝ := c / (2 : ℝ) ^ ((3 : ℝ) / 2)
  let M : ℝ := 2 * C + 2
  let K' : ℝ := (K + 1) * Real.exp (d * M ^ ((3 : ℝ) / 2))
  have hd : 0 < d := div_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  have hM : 0 < M := by dsimp [M]; linarith
  have hK' : 0 < K' := mul_pos (by linarith) (Real.exp_pos _)
  refine ⟨K', d, hK', hd, ?_⟩
  intro n t ht P _ hB hind
  let μ := rectangleBrownianInputLaw n P
  let s := Real.sqrt (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 6)
  let b := 2 * Real.sqrt ((n.val : ℝ) * (t : ℝ))
  let X := fun g => shortExitBulkValue n 0 t zero_le g
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr ht)
    (Real.rpow_pos_of_pos (by exact_mod_cast n.pos) _)
  obtain ⟨hX, habs, hbound⟩ := hmean n t ht P hB hind
  change Integrable X μ at hX
  change Integrable (fun g => |X g - b|) μ at habs
  change (∫ g, |X g - b| ∂μ) ≤ C * s at hbound
  refine ⟨hX, ?_⟩
  -- The integral triangle inequality controls the change of center.
  have hshift : |(∫ g, X g ∂μ) - b| ≤ C * s := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun g => X g - b)
    rw [integral_sub hX (integrable_const b)] at h
    simpa only [Real.norm_eq_abs, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using h.trans hbound
  intro m hm
  change μ.real {g | m * s ≤ |X g - ∫ h, X h ∂μ|} ≤ _
  -- Use total probability at bounded thresholds and the original tail beyond them.
  by_cases hsmall : m ≤ M
  · have hp : m ^ ((3 : ℝ) / 2) ≤ M ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hm hsmall (by norm_num)
    have he : 1 ≤ Real.exp (d * M ^ ((3 : ℝ) / 2)) * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith only [hp, hd])
    have hprob : μ.real {g | m * s ≤ |X g - ∫ h, X h ∂μ|} ≤ 1 := by
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using (measureReal_mono (μ := μ)
        (Set.subset_univ {g | m * s ≤ |X g - ∫ h, X h ∂μ|}))
    dsimp only [K']
    nlinarith only [hprob, he, hK, Real.exp_pos (-d * m ^ ((3 : ℝ) / 2))]
  · have hmM : M ≤ m := le_of_lt (lt_of_not_ge hsmall)
    have hthreshold : (m / 2) * s + C * s ≤ m * s := by
      dsimp [M] at hmM
      nlinarith only [hmM, hs]
    have hsubset : {g | m * s ≤ |X g - ∫ h, X h ∂μ|} ⊆
        {g | (m / 2) * s ≤ |X g - b|} := by
      intro g hg
      have htri : |X g - ∫ h, X h ∂μ| ≤ |X g - b| + |(∫ h, X h ∂μ) - b| := by
        have h := abs_add_le (X g - b) (b - ∫ h, X h ∂μ)
        rw [abs_sub_comm b] at h
        convert h using 1; ring_nf
      simp only [Set.mem_ofPred_eq] at *
      linarith only [hg, htri, hshift, hthreshold]
    have ht' := htail n t ht P hB hind (m / 2) (by positivity)
    change μ.real {g | (m / 2) * s ≤ |X g - b|} ≤ _ at ht'
    have heq : c * (m / 2) ^ ((3 : ℝ) / 2) = d * m ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow hm (by norm_num)]
      dsimp [d]
      ring
    have hfac : K ≤ K' := by
      dsimp [K']
      have he : 1 ≤ Real.exp (d * M ^ ((3 : ℝ) / 2)) := Real.one_le_exp
        (mul_nonneg hd.le (Real.rpow_nonneg hM.le _))
      nlinarith only [he, hK]
    calc
      _ ≤ μ.real {g | (m / 2) * s ≤ |X g - b|} := measureReal_mono hsubset
      _ ≤ K * Real.exp (-c * (m / 2) ^ ((3 : ℝ) / 2)) := ht'
      _ ≤ _ := by
        rw [neg_mul, heq, neg_mul]
        exact mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _)

end PathLaws.DL
end
