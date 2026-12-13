module

public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import KPZErgodicity.General.Radon.ScalingQuotient
public import KPZErgodicity.General.Radon.ContinuousDensityBorel
public import KPZErgodicity.AppendixD.Provider.ExistsQuotientTestFamily
public import KPZErgodicity.State.NormalizedProfiles
public import GreensCDRP.Topology.CICM.Coordinates
public import GreensCDRP.Topology.CICM.Measure
public import GreensCDRP.Topology.CICM.Analysis
public import Mathlib

@[expose] public section

/-! # Compact and Gaussian readouts for Radon classes

Auxiliary facts for `Radon509`, `CICM`, and `def:tICP`. Compact tests give the
Borel Gaussian masses; positive continuous densities give full-support measures.
-/

namespace KPZErgodicity.QuotientReadouts

open MeasureTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported

/-- `CICM`: a positive admissible density defines a locally finite measure of full support. -/
theorem density_radon (f : AppendixCExtension.Profile) :
    IsFiniteMeasureOnCompacts (AppendixCExtension.density f) ∧
      (AppendixCExtension.density f).support = Set.univ := by
  have hmem := GreensCDRP.cicm_withDensity_mem_icm f
  have hfinite := GreensCDRP.isFiniteMeasureOnCompacts_of_lintegral_exp_lt_top
    (hmem.2 1 zero_lt_one)
  -- Strict positivity makes Lebesgue measure absolutely continuous with respect to the density.
  have hac : volume ≪ AppendixCExtension.density f :=
    withDensity_absolutelyContinuous' f.2.1.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (f.2.2.1 x)).ne')
  refine ⟨hfinite, Set.eq_univ_of_forall fun x => ?_⟩
  exact hac.support_mono (by rw [Measure.support_eq_univ]; exact Set.mem_univ x)

/-- `CICM`: the density measure, with its full-support and local-finiteness certificates. -/
noncomputable def densityMeasure (f : AppendixCExtension.Profile) :
    AppendixD.FullSupportMeasure :=
  ⟨⟨AppendixCExtension.density f, (density_radon f).1⟩, (density_radon f).2⟩

/-- `CICM`: integrating a compact test against the density varies continuously. -/
theorem continuous_density_test (ψ : C_c(ℝ, ℝ)) :
    Continuous (fun f : AppendixCExtension.Profile =>
      (AppendixD.testIntegral (densityMeasure f).1 ψ).1) := by
  -- Joint evaluation in the compact-open coordinate controls the fixed compact support.
  have hv : Continuous (fun f : AppendixCExtension.Profile =>
      (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val
  have heval : Continuous (fun p : AppendixCExtension.Profile × ℝ => p.1.1 p.2) :=
    Continuous.eval (hv.comp continuous_fst) continuous_snd
  have hc : Continuous (fun p : AppendixCExtension.Profile × ℝ => ψ p.2 * p.1.1 p.2) :=
    (ψ.continuous.comp continuous_snd).mul heval
  have hint := continuousOn_integral_of_compact_support (μ := volume)
    (f := fun f : AppendixCExtension.Profile => fun x : ℝ => ψ x * f.1 x)
    ψ.hasCompactSupport hc.continuousOn
    (s := Set.univ) (fun f x _ hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  have heq (f : AppendixCExtension.Profile) :
      (AppendixD.testIntegral (densityMeasure f).1 ψ).1 = ∫ x, ψ x * f.1 x :=
    GreensCDRP.integral_withDensity_ofReal f.2.1 (fun x => (f.2.2.1 x).le) ψ
  simp_rw [heq]
  exact continuousOn_univ.mp hint

/-- `CICM`: the finer density topology maps continuously into the vague full-support topology. -/
theorem continuous_densityMeasure :
    Continuous[AppendixCExtension.instTopologicalSpaceProfile, AppendixD.fullSupportTopology]
      densityMeasure := by
  apply continuous_induced_rng.mpr
  apply continuous_iInf_rng.mpr
  intro ψ
  exact continuous_induced_rng.mpr (continuous_density_test ψ)

/-- `CICM`: proportional continuous densities agree pointwise with the same multiplier. -/
theorem density_scaling (f g : AppendixCExtension.Profile) (c : ℝ≥0) (hc : 0 < c)
    (h : AppendixCExtension.density f = c • AppendixCExtension.density g) :
    ∀ x, f.1 x = (c : ℝ) * g.1 x := by
  have hscaled : c • AppendixCExtension.density g =
      volume.withDensity (fun x => ENNReal.ofReal ((c : ℝ) * g.1 x)) := by
    change (c : ℝ≥0∞) • (volume.withDensity (fun x => ENNReal.ofReal (g.1 x))) = _
    rw [← withDensity_smul (c : ℝ≥0∞)
      g.2.1.measurable.ennreal_ofReal]
    congr 1
    funext x
    change (c : ℝ≥0∞) * ENNReal.ofReal (g.1 x) = _
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hae := (withDensity_eq_iff_of_sigmaFinite
    f.2.1.measurable.ennreal_ofReal.aemeasurable
    (continuous_const.mul g.2.1).measurable.ennreal_ofReal.aemeasurable).mp
      (h.trans hscaled)
  have hreal : f.1 =ᵐ[volume] fun x => (c : ℝ) * g.1 x := by
    filter_upwards [hae] with x hx
    change ENNReal.ofReal (f.1 x) = ENNReal.ofReal ((c : ℝ) * g.1 x) at hx
    have ht := congrArg ENNReal.toReal hx
    simpa only [ENNReal.toReal_ofReal (f.2.2.1 x).le,
      ENNReal.toReal_ofReal (mul_pos (NNReal.coe_pos.mpr hc) (g.2.2.1 x)).le] using ht
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hreal f.2.1 (continuous_const.mul g.2.1))

/-- `def:tICP`: positive finite scaling preserves Gaussian admissibility. -/
theorem icm_smul_iff (μ : Measure ℝ) (c : ℝ≥0) (hc : 0 < c) :
    c • μ ∈ GreensCDRP.icm ↔ μ ∈ GreensCDRP.icm := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hc).ne'
  constructor
  · intro h
    refine ⟨fun hz => h.1 (by rw [hz, smul_zero]), fun a ha => ?_⟩
    have hi := h.2 a ha
    rw [lintegral_smul_measure] at hi
    change (c : ℝ≥0∞) * _ < ⊤ at hi
    rcases ENNReal.mul_lt_top_iff.mp hi with hi | hi | hi
    · exact hi.2
    · exact False.elim (hc0 hi)
    · exact hi ▸ ENNReal.zero_lt_top
  · intro h
    refine ⟨?_, fun a ha => ?_⟩
    · intro hz
      have hz' := congrArg (fun ν : Measure ℝ => c⁻¹ • ν) hz
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, smul_zero] at hz'
      exact h.1 hz'
    · rw [lintegral_smul_measure]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (h.2 a ha)

/-- `def:tICP`: a compactly supported truncation of a Gaussian test. -/
noncomputable def gaussianCompactTest (a : ℝ) (n : ℕ) : C_c(ℝ, ℝ) :=
  ⟨⟨fun x => max 0 (min 1 ((n : ℝ) + 1 - |x|)) * Real.exp (-(a * x ^ 2)),
    (GreensCDRP.continuous_cutoff n).mul (by fun_prop)⟩,
    (GreensCDRP.hasCompactSupport_cutoff n).mul_right⟩

/-- `def:tICP`: Gaussian masses are countable suprema of compact-test readouts. -/
theorem gaussian_lintegral_eq_iSup (a : ℝ) (μ : AppendixD.PositiveRadonMeasure) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂μ.1) =
      ⨆ n : ℕ, ENNReal.ofReal ((AppendixD.testIntegral μ (gaussianCompactTest a n)).1) := by
  let : IsFiniteMeasureOnCompacts μ.1 := μ.2
  have hn (n : ℕ) (x : ℝ) : 0 ≤ gaussianCompactTest a n x :=
    mul_nonneg (GreensCDRP.cutoff_nonneg _ _) (Real.exp_pos _).le
  have hm : Monotone (fun n : ℕ => fun x => ENNReal.ofReal (gaussianCompactTest a n x)) := by
    intro n m hnm x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply max_le_max_left
    apply min_le_min_left
    have hnreal : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    linarith only [hnreal]
  have hsup (x : ℝ) :
      (⨆ n : ℕ, ENNReal.ofReal (gaussianCompactTest a n x)) =
        ENNReal.ofReal (Real.exp (-(a * x ^ 2))) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (Real.exp_pos _).le (GreensCDRP.cutoff_le_one _ _)
    · obtain ⟨n, hn⟩ := exists_nat_ge |x|
      have heq : gaussianCompactTest a n x = Real.exp (-(a * x ^ 2)) := by
        change max 0 (min 1 ((n : ℝ) + 1 - |x|)) * _ = _
        rw [GreensCDRP.cutoff_eq_one hn, one_mul]
      rw [← heq]
      exact le_iSup (fun n => ENNReal.ofReal (gaussianCompactTest a n x)) n
  simp_rw [← hsup]
  rw [lintegral_iSup (f := fun n x => ENNReal.ofReal (gaussianCompactTest a n x))
    (fun n => (gaussianCompactTest a n).continuous.measurable.ennreal_ofReal) hm]
  apply iSup_congr
  intro n
  exact (ofReal_integral_eq_lintegral_ofReal
    ((gaussianCompactTest a n).continuous.integrable_of_hasCompactSupport
      (gaussianCompactTest a n).hasCompactSupport) (ae_of_all _ (hn n))).symm

/-- `def:tICP`: Gaussian mass is Borel in the vague topology. -/
theorem measurable_gaussian_mass (a : ℝ) :
    @Measurable AppendixD.PositiveRadonMeasure ℝ≥0∞
      (@borel AppendixD.PositiveRadonMeasure AppendixD.vagueTopology) inferInstance
      (fun μ => ∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂μ.1) := by
  let : TopologicalSpace AppendixD.PositiveRadonMeasure := AppendixD.vagueTopology
  let : MeasurableSpace AppendixD.PositiveRadonMeasure := borel AppendixD.PositiveRadonMeasure
  let : BorelSpace AppendixD.PositiveRadonMeasure := ⟨rfl⟩
  simp_rw [gaussian_lintegral_eq_iSup]
  exact Measurable.iSup (fun n =>
    (continuous_iInf_dom (i := gaussianCompactTest a n) continuous_induced_dom).measurable.ennreal_ofReal)

/-- `def:tICP`: reciprocal integer Gaussian parameters suffice for every positive parameter. -/
theorem icm_iff_countable (μ : Measure ℝ) :
    μ ∈ GreensCDRP.icm ↔ μ ≠ 0 ∧ ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (Real.exp (-((1 / (n + 1 : ℝ)) * x ^ 2))) ∂μ) < ⊤ := by
  constructor
  · intro h
    exact ⟨h.1, fun n => h.2 _ (by positivity)⟩
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
    apply lt_of_le_of_lt (lintegral_mono fun x => ?_) (h n)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right hn.le (sq_nonneg x))

/-- `def:tICP`: Gaussian admissibility is Borel among full-support Radon measures. -/
theorem measurableSet_nonexplosive_measures :
    @MeasurableSet AppendixD.FullSupportMeasure
      (@borel AppendixD.FullSupportMeasure AppendixD.fullSupportTopology)
      {μ | μ.1.1 ∈ GreensCDRP.icm} := by
  let : TopologicalSpace AppendixD.PositiveRadonMeasure := AppendixD.vagueTopology
  let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
  let : MeasurableSpace AppendixD.FullSupportMeasure := borel AppendixD.FullSupportMeasure
  let : BorelSpace AppendixD.FullSupportMeasure := ⟨rfl⟩
  have hz (μ : AppendixD.FullSupportMeasure) : μ.1.1 ≠ 0 := by
    intro h
    have hs := μ.2
    rw [h, Measure.support_zero] at hs
    exact Set.univ_nonempty.ne_empty hs.symm
  have heq : {μ : AppendixD.FullSupportMeasure | μ.1.1 ∈ GreensCDRP.icm} =
      ⋂ n : ℕ, {μ | (∫⁻ x, ENNReal.ofReal
        (Real.exp (-((1 / (n + 1 : ℝ)) * x ^ 2))) ∂μ.1.1) < ⊤} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact (icm_iff_countable μ.1.1).trans (and_iff_right (hz μ))
  rw [heq]
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_lt ((measurable_gaussian_mass _).comp
    (continuous_induced_dom (f := (Subtype.val : AppendixD.FullSupportMeasure →
      AppendixD.PositiveRadonMeasure))).borel_measurable) measurable_const

end KPZErgodicity.QuotientReadouts

end
