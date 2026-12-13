module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Proofs.BarycentreBind
public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExtremeDecomposition

private theorem probability_normalized_restrict {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (s : Set X) (hs : (μ : Measure X) s ≠ 0) :
    IsProbabilityMeasure (((μ : Measure X) s)⁻¹ • (μ : Measure X).restrict s) := by
  constructor
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hs (measure_ne_top _ _)

/-- Dynkin §2.2: an extreme point of M is extreme among the measures of M,
with no countability premise. -/
theorem isExtremePoint_binary_of_isExtremePoint {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (P : ProbabilityMeasure Ω)
    (hP : IsExtremePoint M P) :
    (P : Measure Ω) ∈ Set.extremePoints ℝ≥0∞
      ((fun R : ProbabilityMeasure Ω => (R : Measure Ω)) '' M) := by
  classical
  obtain ⟨hPM, hext⟩ := hP
  refine ⟨⟨P, hPM, rfl⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩ _ ⟨S, hS, rfl⟩ ⟨a, b, ha, _, hab, hsum⟩
  let r : M := ⟨R, hR⟩
  let s : M := ⟨S, hS⟩
  -- A binary mixture is represented by the corresponding two-point law.
  let ν : ProbabilityMeasure M := ⟨a • Measure.dirac r + b • Measure.dirac s,
    ⟨by simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]; exact hab⟩⟩
  have hrows : Measurable (fun T : M => (T.val : Measure Ω)) :=
    measurable_subtype_coe.comp measurable_subtype_coe
  have hbary : IsBarycentre M ν P := by
    apply (isBarycentre_iff_eq_bind_provider M ν P).2
    apply Measure.ext
    intro A hA
    rw [Measure.bind_apply hA hrows.aemeasurable]
    change (P : Measure Ω) A =
      ∫⁻ T : M, (T.val : Measure Ω) A ∂(a • Measure.dirac r + b • Measure.dirac s)
    have heval : Measurable (fun T : M => (T.val : Measure Ω) A) :=
      (Measure.measurable_coe hA).comp hrows
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' r heval, lintegral_dirac' s heval]
    exact (congrArg (fun m : Measure Ω => m A) hsum).symm
  have hν := hext ν hbary
  -- An evaluation cylinder separating R from P would have positive two-point mass.
  apply Measure.ext
  intro A hA
  by_contra hne
  let D : Set M := {T | (T.val : Measure Ω) A ≠ (P : Measure Ω) A}
  have hD : MeasurableSet D :=
    (((Measure.measurable_coe hA).comp hrows) (measurableSet_singleton _)).compl
  have hmass : a ≤ (ν : Measure M) D := by
    change a ≤ (a • Measure.dirac r + b • Measure.dirac s) D
    rw [Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (show r ∈ D from hne), smul_eq_mul, mul_one]
    exact le_add_right le_rfl
  have hzero : (ν : Measure M) D = 0 := by
    rw [hν, Measure.dirac_apply' _ hD]
    exact Set.indicator_of_notMem (show (⟨P, hPM⟩ : M) ∉ D from not_not_intro rfl) _
  exact ha.ne' (le_zero_iff.mp (hmass.trans_eq hzero))

private theorem binary_extreme_evaluation {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (hM : IsConvexClass M)
    (P : ProbabilityMeasure Ω)
    (hext : (P : Measure Ω) ∈ Set.extremePoints ℝ≥0∞
      ((fun R : ProbabilityMeasure Ω => (R : Measure Ω)) '' M))
    (μ : ProbabilityMeasure M) (hbary : IsBarycentre M μ P)
    (A : Set Ω) (hA : MeasurableSet A) :
    ∀ᵐ R ∂(μ : Measure M), (R.val : Measure Ω) A = (P : Measure Ω) A := by
  classical
  let f : M → ℝ≥0∞ := fun R => (R.val : Measure Ω) A
  let c : ℝ≥0∞ := (P : Measure Ω) A
  have hf : Measurable f := (hbary A hA).1
  have hint : ∫⁻ R, f R ∂(μ : Measure M) = c := (hbary A hA).2.symm
  have hc : c ≠ ∞ := measure_ne_top _ _
  -- Split a nonconstant evaluation at its mean, as in the §2.1 comparison.
  let D : Set M := {R | c < f R}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hf
  have hle : f ≤ᵐ[(μ : Measure M)] (fun _ => c) := by
    by_contra hnot
    have hpos : (μ : Measure M) D ≠ 0 := by
      intro hz
      apply hnot
      apply ae_iff.2
      simpa only [not_le] using hz
    have hcompl : (μ : Measure M) Dᶜ ≠ 0 := by
      intro hz
      have hlt : ∀ᵐ R ∂(μ : Measure M), c < f R := by
        exact mem_ae_iff.2 hz
      have hstrict := lintegral_strict_mono (μ := (μ : Measure M))
        (NeZero.ne _) hf.aemeasurable (by simpa only [lintegral_const,
          measure_univ, mul_one] using hc) hlt
      rw [hint, lintegral_const, measure_univ, mul_one] at hstrict
      exact (lt_irrefl c) hstrict
    -- Normalize both restrictions and use closure under barycentres.
    let ν : ProbabilityMeasure M := ⟨((μ : Measure M) D)⁻¹ •
      (μ : Measure M).restrict D, probability_normalized_restrict μ D hpos⟩
    let ξ : ProbabilityMeasure M := ⟨((μ : Measure M) Dᶜ)⁻¹ •
      (μ : Measure M).restrict Dᶜ, probability_normalized_restrict μ Dᶜ hcompl⟩
    obtain ⟨R, hR⟩ := hM ν
    obtain ⟨S, hS⟩ := hM ξ
    have hν : (μ : Measure M) D • (ν : Measure M) = (μ : Measure M).restrict D := by
      change (μ : Measure M) D • (((μ : Measure M) D)⁻¹ • _) = _
      rw [smul_smul, ENNReal.mul_inv_cancel hpos (measure_ne_top _ _), one_smul]
    have hξ : (μ : Measure M) Dᶜ • (ξ : Measure M) = (μ : Measure M).restrict Dᶜ := by
      change (μ : Measure M) Dᶜ • (((μ : Measure M) Dᶜ)⁻¹ • _) = _
      rw [smul_smul, ENNReal.mul_inv_cancel hcompl (measure_ne_top _ _), one_smul]
    have hsplit : (μ : Measure M) D • (R.val : Measure Ω) +
        (μ : Measure M) Dᶜ • (S.val : Measure Ω) = (P : Measure Ω) := by
      apply Measure.ext
      intro B hB
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        (hR B hB).2, (hS B hB).2, (hbary B hB).2,
        ← lintegral_smul_measure, ← lintegral_smul_measure, hν, hξ,
        ← lintegral_add_measure, Measure.restrict_add_restrict_compl hD]
    have hweights : (μ : Measure M) D + (μ : Measure M) Dᶜ = 1 := by
      rw [measure_add_measure_compl hD, measure_univ]
    have hRP : (R.val : Measure Ω) = (P : Measure Ω) :=
      hext.2 ⟨R.val, R.property, rfl⟩ ⟨S.val, S.property, rfl⟩
        ⟨(μ : Measure M) D, (μ : Measure M) Dᶜ,
          pos_iff_ne_zero.2 hpos, pos_iff_ne_zero.2 hcompl, hweights, hsplit⟩
    -- The upper conditional mean is strictly above the original mean.
    have hupper : ∀ᵐ T ∂(ν : Measure M), c < f T :=
      Measure.ae_smul_measure (ae_restrict_mem hD) _
    have hstrict := lintegral_strict_mono (μ := (ν : Measure M))
      (NeZero.ne _) hf.aemeasurable (by simpa only [lintegral_const,
        measure_univ, mul_one] using hc) hupper
    rw [lintegral_const, measure_univ, mul_one, ← (hR A hA).2, hRP] at hstrict
    exact (lt_irrefl c) hstrict
  -- Equality of the integral with the mean now forces equality almost surely.
  exact ae_eq_of_ae_le_of_lintegral_le hle (hint ▸ hc)
    measurable_const.aemeasurable (by rw [lintegral_const, measure_univ, mul_one, hint])

/-- For a barycentrically convex class on a countably generated space, Dynkin's
extreme points (§2.1–§2.3) are exactly the extreme points defined by binary mixtures.
The reverse implication splits a representing law at a determining evaluation. -/
theorem isExtremePoint_iff_binary_of_convexClass {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (M : Set (ProbabilityMeasure Ω))
    (hM : IsConvexClass M) (P : ProbabilityMeasure Ω) :
    IsExtremePoint M P ↔ (P : Measure Ω) ∈ Set.extremePoints ℝ≥0∞
      ((fun R : ProbabilityMeasure Ω => (R : Measure Ω)) '' M) := by
  classical
  constructor
  · exact isExtremePoint_binary_of_isExtremePoint M P
  · intro hext
    obtain ⟨Q, hQ, hQP⟩ := hext.1
    have hP : P ∈ M := ProbabilityMeasure.toMeasure_injective hQP ▸ hQ
    refine ⟨hP, ?_⟩
    intro μ hbary
    -- Intersect the countably many full evaluation events that determine a law.
    obtain ⟨𝒜, hcount, hmeas, hsep⟩ :=
      all_probabilities_isSeparableClass_provider (Ω := Ω)
    have hevals : ∀ᵐ R ∂(μ : Measure M),
        ∀ A ∈ 𝒜, (R.val : Measure Ω) A = (P : Measure Ω) A :=
      (ae_ball_iff hcount).2 fun A hA =>
        binary_extreme_evaluation M hM P hext μ hbary A (hmeas A hA)
    have hrows : ∀ᵐ R ∂(μ : Measure M), R = (⟨P, hP⟩ : M) := by
      filter_upwards [hevals] with R hR
      apply Subtype.ext
      exact hsep R.val (Set.mem_univ _) P (Set.mem_univ _) hR
    -- An almost surely constant representing law is the Dirac law at P.
    calc
      (μ : Measure M) = (μ : Measure M).map id := Measure.map_id.symm
      _ = (μ : Measure M).map (fun _ => (⟨P, hP⟩ : M)) := Measure.map_congr hrows
      _ = Measure.dirac (⟨P, hP⟩ : M) := by
        rw [Measure.map_const, measure_univ, one_smul]

end ExtremeDecomposition

end
