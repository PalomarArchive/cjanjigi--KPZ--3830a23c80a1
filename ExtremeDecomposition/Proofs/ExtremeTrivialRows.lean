module

public import ExtremeDecomposition.Proofs.TrivialRowRepresentation
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1, steps 6°–7°: the extreme laws are exactly those
trivial on the field of a common conditional kernel with rows in the class. -/
theorem isExtremePoint_iff_trivial_of_common_kernel {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hsep : @IsSeparableClass Ω m M) (hcond : @IsCommonConditionalKernel Ω m M m₀ Q)
    (hrows : @HasRowsInClass Ω m M Q) (P : M) :
    @IsExtremePoint Ω m M P.val ↔ @IsTrivialOn Ω m P.val m₀ := by
  classical
  let : MeasurableSpace Ω := m
  constructor
  · intro hext
    -- Step 6°: the representing law from step 4° must be Dirac at P.
    obtain ⟨μ, _, hbary, htriv⟩ :=
      exists_trivial_row_representation M m₀ Q hsep hcond hrows P
    obtain ⟨hP, hdirac⟩ := hext
    have hμ : (μ : Measure M) = Measure.dirac (⟨P.val, hP⟩ : M) := hdirac μ hbary
    -- The measurable trivial-law class from step 2° therefore contains P.
    rw [hμ] at htriv
    exact (ae_dirac_iff (trivial_rows_criterion M m₀ Q hsep hcond hrows).1).mp htriv
  · intro htriv
    refine ⟨P.property, ?_⟩
    intro μ hbary
    have heq := (trivialOn_iff_ae_kernelRow_eq M m₀ Q hsep hcond hrows
      P.val P.property).mp htriv
    obtain ⟨𝒜, hcount, hmeas, hseparate⟩ := hsep
    -- Step 7°: use the ambient measurable event of agreement on the separator.
    let B : Set Ω := {ω | ∀ A ∈ 𝒜, Q.val ω A = (P.val : Measure Ω) A}
    have hB : MeasurableSet B := by
      change MeasurableSet {ω | ∀ A ∈ 𝒜, Q.val ω A = (P.val : Measure Ω) A}
      simp only [ofPred_forall]
      exact MeasurableSet.biInter hcount (fun A hA =>
        measurableSet_eq_fun (Q.val.measurable_coe (hmeas A hA)) measurable_const)
    have hfull : ∀ᵐ ω ∂(P.val : Measure Ω), ω ∈ B := by
      filter_upwards [heq] with ω hω A _
      exact congrArg (fun R : ProbabilityMeasure Ω => (R : Measure Ω) A) hω
    have hPB : (P.val : Measure Ω) B = 1 := (mem_ae_iff_prob_eq_one hB).mp hfull
    -- The barycentre identity forces almost every component to charge B fully.
    have hint : (∫⁻ R : M, (R.val : Measure Ω) B ∂(μ : Measure M)) = 1 :=
      (hbary B hB).2.symm.trans hPB
    have hcomponent : ∀ᵐ R ∂(μ : Measure M), (R.val : Measure Ω) B = 1 := by
      exact ae_eq_of_ae_le_of_lintegral_le
        (ae_of_all _ (fun _ => prob_le_one))
        (by rw [hint]; exact ENNReal.one_ne_top) measurable_const.aemeasurable
        (by simp only [lintegral_const, measure_univ, mul_one, hint, le_refl])
    -- Integrate the conditional equations under each such component, then separate.
    have hpoint : ∀ᵐ R ∂(μ : Measure M), R = P := by
      filter_upwards [hcomponent] with R hR
      apply Subtype.ext
      apply hseparate R.val R.property P.val P.property
      intro A hA
      have hRB : ∀ᵐ ω ∂(R.val : Measure Ω), ω ∈ B :=
        (mem_ae_iff_prob_eq_one hB).mpr hR
      have hconstant : (fun ω => (Q.val ω A).toReal) =ᵐ[(R.val : Measure Ω)]
          (fun _ => (P.val : Measure Ω).real A) := by
        filter_upwards [hRB] with ω hω
        exact congrArg ENNReal.toReal (hω A hA)
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      calc
        ((R.val : Measure Ω) A).toReal =
            ∫ ω, A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂(R.val : Measure Ω) :=
          (integral_indicator_one (hmeas A hA)).symm
        _ = ∫ ω, (R.val : Measure Ω)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] ω
            ∂(R.val : Measure Ω) := (integral_condExp hcond.1).symm
        _ = ∫ ω, (Q.val ω A).toReal ∂(R.val : Measure Ω) :=
          integral_congr_ae (hcond.2 R.val R.property A (hmeas A hA)).2
        _ = ∫ _ : Ω, (P.val : Measure Ω).real A ∂(R.val : Measure Ω) :=
          integral_congr_ae hconstant
        _ = ((P.val : Measure Ω) A).toReal := by
          simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
            one_smul]
    -- Almost-sure equality of components makes the representing law Dirac.
    calc
      (μ : Measure M) = (μ : Measure M).map id := Measure.map_id.symm
      _ = (μ : Measure M).map (fun _ => P) := Measure.map_congr hpoint
      _ = Measure.dirac P := by rw [Measure.map_const, measure_univ, one_smul]

end ExtremeDecomposition

end
