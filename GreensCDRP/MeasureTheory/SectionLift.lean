module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import GreensCDRP.MeasureTheory.L2Sections
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Sequences
import Mathlib.Tactic

@[expose] public section

namespace GreensCDRP

open MeasureTheory

noncomputable section

private theorem section_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f g : α × β → ℝ} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ y ∂ν, (fun x => f (x,y)) =ᵐ[μ] (fun x => g (x,y)) := by
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

private theorem tensor_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (f : Lp ℝ 2 μ)
    (B : Set β) (hB : MeasurableSet B) (hνB : ν B < ⊤) :
    MemLp (fun q : α × β => f q.1 * B.indicator (fun _ => (1 : ℝ)) q.2)
      2 (μ.prod ν) := by
  have hm : StronglyMeasurable (fun q : α × β =>
      f q.1 * B.indicator (fun _ => (1 : ℝ)) q.2) :=
    ((Lp.stronglyMeasurable f).comp_measurable measurable_fst).mul
      ((stronglyMeasurable_const.indicator hB).comp_measurable measurable_snd)
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  have he : (fun q : α × β =>
      ‖f q.1 * B.indicator (fun _ => (1 : ℝ)) q.2‖ₑ ^ (2 : ENNReal).toReal) =
      (fun q => ‖f q.1‖ₑ ^ 2 * B.indicator (fun _ => (1 : ENNReal)) q.2) := by
    funext q
    by_cases h : q.2 ∈ B <;> simp [h]
  rw [he, MeasureTheory.lintegral_prod_mul
    ((Lp.stronglyMeasurable f).measurable.enorm.pow_const 2).aemeasurable
    ((measurable_const.indicator hB).aemeasurable), lintegral_indicator hB]
  simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using
    ENNReal.mul_lt_top
      (by
        have he : eLpNorm (f : α → ℝ) 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
          simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
            eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
              (Lp.aestronglyMeasurable f)
        rw [← he]
        exact (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f)).lt_top) hνB

private def tensor {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (f : Lp ℝ 2 μ)
    (B : {B : Set β // MeasurableSet B ∧ ν B < ⊤}) : Lp ℝ 2 (μ.prod ν) :=
  (tensor_memLp μ ν f B.1 B.2.1 B.2.2).toLp _

private theorem tensor_coe {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (f : Lp ℝ 2 μ)
    (B : {B : Set β // MeasurableSet B ∧ ν B < ⊤}) :
    (tensor μ ν f B : α × β → ℝ) =ᵐ[μ.prod ν]
      fun q => f q.1 * B.1.indicator (fun _ => (1 : ℝ)) q.2 :=
  MemLp.coeFn_toLp _

private def tensorMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] :
    ((Lp ℝ 2 μ × {B : Set β // MeasurableSet B ∧ ν B < ⊤}) →₀ ℝ) →ₗ[ℝ]
      Lp ℝ 2 (μ.prod ν) :=
  Finsupp.linearCombination ℝ (fun i => tensor μ ν i.1 i.2)

private def tensorSection {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β)
    (a : (Lp ℝ 2 μ × {B : Set β // MeasurableSet B ∧ ν B < ⊤}) →₀ ℝ)
    (y : β) : Lp ℝ 2 μ :=
  Finsupp.linearCombination ℝ
    (fun i => (i.2.1.indicator (fun _ => (1 : ℝ)) y) • i.1) a

private theorem tensorMap_coe {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (a : (Lp ℝ 2 μ × {B : Set β // MeasurableSet B ∧ ν B < ⊤}) →₀ ℝ) :
    (tensorMap μ ν a : α × β → ℝ) =ᵐ[μ.prod ν]
      fun q => ∑ i ∈ a.support, a i * (i.1 q.1 *
        i.2.1.indicator (fun _ => (1 : ℝ)) q.2) := by
  classical
  have ht := (Filter.eventually_all_finset a.support).2
    (fun i _ => tensor_coe μ ν i.1 i.2)
  filter_upwards [Lp.coeFn_linearCombination a (fun i => tensor μ ν i.1 i.2), ht]
    with q hq htq
  change (tensorMap μ ν a : α × β → ℝ) q = _ at hq ⊢
  rw [hq]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i hi => congrArg (a i * ·) (htq i hi))

private theorem tensorSection_coe {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β)
    (a : (Lp ℝ 2 μ × {B : Set β // MeasurableSet B ∧ ν B < ⊤}) →₀ ℝ)
    (y : β) :
    (tensorSection μ ν a y : α → ℝ) =ᵐ[μ]
      fun x => ∑ i ∈ a.support, a i * (i.1 x *
        i.2.1.indicator (fun _ => (1 : ℝ)) y) := by
  classical
  have ht := (Filter.eventually_all_finset a.support).2
    (fun i _ => Lp.coeFn_smul (i.2.1.indicator (fun _ => (1 : ℝ)) y) i.1)
  filter_upwards [Lp.coeFn_linearCombination a
    (fun i => (i.2.1.indicator (fun _ => (1 : ℝ)) y) • i.1), ht] with x hx htx
  change (tensorSection μ ν a y : α → ℝ) x = _ at hx ⊢
  rw [hx]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [htx i hi]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem tensor_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (a : (Lp ℝ 2 μ × {B : Set β // MeasurableSet B ∧ ν B < ⊤}) →₀ ℝ) :
    ∀ᵐ y ∂ν, (tensorSection μ ν a y : α → ℝ) =ᵐ[μ]
      fun x => (tensorMap μ ν a : α × β → ℝ) (x,y) := by
  filter_upwards [section_ae μ ν (tensorMap_coe μ ν a)] with y hy
  exact (tensorSection_coe μ ν a y).trans hy.symm

private def imageTensorMap {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] (μ : Measure α) (ν : Measure β) [SFinite ν] (P : Measure Ω)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 P) :
    ((Lp ℝ 2 μ × {B : Set β // MeasurableSet B ∧ ν B < ⊤}) →₀ ℝ) →ₗ[ℝ]
      Lp ℝ 2 (P.prod ν) :=
  Finsupp.linearCombination ℝ (fun i => tensor P ν (T i.1) i.2)

private theorem image_tensor_sections {α β Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Ω]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (P : Measure Ω) [SFinite P]
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 P)
    (a : (Lp ℝ 2 μ × {B : Set β // MeasurableSet B ∧ ν B < ⊤}) →₀ ℝ) :
    ∀ᵐ y ∂ν, (T (tensorSection μ ν a y) : Ω → ℝ) =ᵐ[P]
      fun ω => (imageTensorMap μ ν P T a : Ω × β → ℝ) (ω,y) := by
  classical
  have hm : (imageTensorMap μ ν P T a : Ω × β → ℝ) =ᵐ[P.prod ν]
      fun q => ∑ i ∈ a.support, a i * ((T i.1) q.1 *
        i.2.1.indicator (fun _ => (1 : ℝ)) q.2) := by
    have ht := (Filter.eventually_all_finset a.support).2
      (fun i _ => tensor_coe P ν (T i.1) i.2)
    filter_upwards [Lp.coeFn_linearCombination a (fun i => tensor P ν (T i.1) i.2), ht]
      with q hq htq
    change (imageTensorMap μ ν P T a : Ω × β → ℝ) q = _ at hq ⊢
    rw [hq]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i hi => congrArg (a i * ·) (htq i hi))
  have hs (y : β) : (T (tensorSection μ ν a y) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i ∈ a.support, a i * ((T i.1) ω *
        i.2.1.indicator (fun _ => (1 : ℝ)) y) := by
    have he : T (tensorSection μ ν a y) =
        Finsupp.linearCombination ℝ
          (fun i => (i.2.1.indicator (fun _ => (1 : ℝ)) y) • T i.1) a := by
      simp [tensorSection, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, map_smul]
    rw [he]
    have ht := (Filter.eventually_all_finset a.support).2
      (fun i _ => Lp.coeFn_smul (i.2.1.indicator (fun _ => (1 : ℝ)) y) (T i.1))
    filter_upwards [Lp.coeFn_linearCombination a
      (fun i => (i.2.1.indicator (fun _ => (1 : ℝ)) y) • T i.1), ht] with ω hω htω
    rw [hω]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [htω i hi]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  filter_upwards [section_ae P ν hm] with y hy
  exact (hs y).trans hy.symm

private theorem tensor_norm_bound {α β Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Ω]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (P : Measure Ω) [SFinite P] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 P)
    (a : (Lp ℝ 2 μ × {B : Set β // MeasurableSet B ∧ ν B < ⊤}) →₀ ℝ) :
    ‖imageTensorMap μ ν P T a‖ ≤ ‖T‖ * ‖tensorMap μ ν a‖ := by
  have hleft : eLpNorm (imageTensorMap μ ν P T a : Ω × β → ℝ) 2 (P.prod ν) ^ 2 =
      ∫⁻ y, ‖T (tensorSection μ ν a y)‖ₑ ^ 2 ∂ν := by
    rw [← lintegral_eLpNorm_section_sq P ν (imageTensorMap μ ν P T a)]
    apply lintegral_congr_ae
    filter_upwards [image_tensor_sections μ ν P T a] with y hy
    rw [eLpNorm_congr_ae hy.symm, ← Lp.enorm_def]
  have hright : eLpNorm (tensorMap μ ν a : α × β → ℝ) 2 (μ.prod ν) ^ 2 =
      ∫⁻ y, ‖tensorSection μ ν a y‖ₑ ^ 2 ∂ν := by
    rw [← lintegral_eLpNorm_section_sq μ ν (tensorMap μ ν a)]
    apply lintegral_congr_ae
    filter_upwards [tensor_sections μ ν a] with y hy
    rw [eLpNorm_congr_ae hy.symm, ← Lp.enorm_def]
  have hb : ‖imageTensorMap μ ν P T a‖ₑ ^ 2 ≤
      (‖T‖ₑ * ‖tensorMap μ ν a‖ₑ) ^ 2 := by
    rw [Lp.enorm_def, hleft, mul_pow, Lp.enorm_def, hright,
      ← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono
    intro y
    simpa only [mul_pow] using pow_le_pow_left' (T.le_opENorm (tensorSection μ ν a y)) 2
  have hb' := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)) hb
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, toReal_enorm] at hb'
  nlinarith [mul_nonneg (norm_nonneg T) (norm_nonneg (tensorMap μ ν a)), norm_nonneg (imageTensorMap μ ν P T a), norm_nonneg T,
    norm_nonneg (tensorMap μ ν a)]

private theorem tensor_rectangle {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (A : Set α) (B : Set β) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A < ⊤) (hνB : ν B < ⊤) :
    tensor μ ν (indicatorConstLp 2 hA hμA.ne (1 : ℝ)) ⟨B,hB,hνB⟩ =
      indicatorConstLp 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hμA hνB).ne) (1 : ℝ) := by
  apply Lp.ext
  have hf := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν) |>.ae
    (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hμA.ne) (c := (1 : ℝ)))
  filter_upwards [tensor_coe μ ν (indicatorConstLp 2 hA hμA.ne (1 : ℝ)) ⟨B,hB,hνB⟩,
    hf, indicatorConstLp_coeFn (p := 2) (hs := hA.prod hB)
      (hμs := (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hμA hνB).ne))
      (c := (1 : ℝ))] with q hq hfq hrect
  rw [hq,hfq,hrect]
  by_cases ha : q.1 ∈ A <;> by_cases hb : q.2 ∈ B <;> simp [ha,hb]

private theorem tensor_dense {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] :
    DenseRange (tensorMap μ ν) := by
  classical
  let D := LinearMap.range (tensorMap μ ν)
  have hD : D.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro H hH
    have hzrect (A : Set α) (B : Set β) (hA : MeasurableSet A) (hB : MeasurableSet B)
        (hμA : μ A < ⊤) (hνB : ν B < ⊤) :
        ∫ q in A ×ˢ B, H q ∂μ.prod ν = 0 := by
      have hm : tensor μ ν (indicatorConstLp 2 hA hμA.ne (1 : ℝ)) ⟨B,hB,hνB⟩ ∈ D := by
        refine ⟨Finsupp.single (indicatorConstLp 2 hA hμA.ne (1 : ℝ), ⟨B,hB,hνB⟩) 1, ?_⟩
        simp [tensorMap]
      have hi := (D.mem_orthogonal H).mp hH _ hm
      rw [tensor_rectangle μ ν A B hA hB hμA hνB,
        L2.inner_indicatorConstLp_one] at hi
      exact hi
    let C : ℕ × ℕ → Set (α × β) := fun n =>
      spanningSets μ n.1 ×ˢ spanningSets ν n.2
    have hcover : (⋃ n, C n) = Set.univ := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp (iUnion_spanningSets μ) q.1
      obtain ⟨j, hj⟩ := Set.iUnion_eq_univ_iff.mp (iUnion_spanningSets ν) q.2
      exact ⟨(i,j),hi,hj⟩
    have hzC (n : ℕ × ℕ) : (H : α × β → ℝ) =ᵐ[(μ.prod ν).restrict (C n)] 0 := by
      have hi : Integrable (H : α × β → ℝ) ((μ.prod ν).restrict (C n)) :=
        integrableOn_Lp_of_measure_ne_top H (by norm_num)
          (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top
            (measure_spanningSets_lt_top μ n.1) (measure_spanningSets_lt_top ν n.2)).ne)
      apply hi.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
      rw [withDensityᵥ_zero]
      apply VectorMeasure.ext_of_generateFrom
        {s : Set (α × β) | ∃ A : Set α, MeasurableSet A ∧
          ∃ B : Set β, MeasurableSet B ∧ A ×ˢ B = s}
      · rintro _ ⟨A,hA,B,hB,rfl⟩
        rw [withDensityᵥ_apply hi (hA.prod hB)]
        simp only [zero_apply]
        rw [Measure.restrict_restrict (hA.prod hB)]
        have he : (A ×ˢ B) ∩ C n =
            (A ∩ spanningSets μ n.1) ×ˢ (B ∩ spanningSets ν n.2) := by
          ext q
          simp only [Set.mem_inter_iff, Set.mem_prod, C]
          tauto
        rw [he]
        exact hzrect _ _ (hA.inter (measurableSet_spanningSets μ n.1))
          (hB.inter (measurableSet_spanningSets ν n.2))
          ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n.1))
          ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n.2))
      · exact generateFrom_prod.symm
      · exact isPiSystem_prod
      · rw [withDensityᵥ_apply hi MeasurableSet.univ]
        simp only [Measure.restrict_univ, zero_apply]
        exact hzrect _ _ (measurableSet_spanningSets μ n.1)
          (measurableSet_spanningSets ν n.2)
          (measure_spanningSets_lt_top μ n.1) (measure_spanningSets_lt_top ν n.2)
    have hz : (H : α × β → ℝ) =ᵐ[μ.prod ν] 0 := by
      have hzero : (H : α × β → ℝ) =ᵐ[(μ.prod ν).restrict (⋃ n, C n)] 0 :=
        (ae_eq_restrict_iUnion_iff C _ _).2 hzC
      simpa only [hcover, Measure.restrict_univ] using hzero
    exact Lp.ext (hz.trans (Lp.coeFn_zero ℝ 2 (μ.prod ν)).symm)
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr hD)

private theorem lift_on_limit {α β Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Ω]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (P : Measure Ω) [SigmaFinite P] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 P)
    (Φ : Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 (P.prod ν))
    (hΦ : ∀ a, Φ (tensorMap μ ν a) = imageTensorMap μ ν P T a)
    (F : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, ∃ Fy : Lp ℝ 2 μ,
      ((Fy : α → ℝ) =ᵐ[μ] fun x => F (x,y)) ∧
      ((fun ω => (Φ F) (ω,y)) =ᵐ[P] (T Fy : Ω → ℝ)) := by
  classical
  have hd := tensor_dense μ ν
  obtain ⟨U,hU,hUF⟩ := mem_closure_iff_seq_limit.mp (hd F)
  choose a ha using hU
  have hA : Filter.Tendsto (fun n => tensorMap μ ν (a n)) Filter.atTop (nhds F) := by
    simpa only [ha] using hUF
  obtain ⟨φ,hφ,hsrc⟩ := exists_subseq_ae_tendsto_eLpNorm_section μ ν
    (fun n => tensorMap μ ν (a n)) F hA
  have hB : Filter.Tendsto (fun n => Φ (tensorMap μ ν (a (φ n))))
      Filter.atTop (nhds (Φ F)) :=
    (Φ.continuous.tendsto F).comp (hA.comp hφ.tendsto_atTop)
  obtain ⟨ψ,hψ,htgt⟩ := exists_subseq_ae_tendsto_eLpNorm_section P ν
    (fun n => Φ (tensorMap μ ν (a (φ n)))) (Φ F) hB
  have hsections : ∀ᵐ y ∂ν, ∀ n : ℕ,
      ((tensorSection μ ν (a (φ (ψ n))) y : α → ℝ) =ᵐ[μ]
        fun x => (tensorMap μ ν (a (φ (ψ n)))) (x,y)) ∧
      ((T (tensorSection μ ν (a (φ (ψ n))) y) : Ω → ℝ) =ᵐ[P]
        fun ω => (Φ (tensorMap μ ν (a (φ (ψ n))))) (ω,y)) := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [tensor_sections μ ν (a (φ (ψ n))),
      image_tensor_sections μ ν P T (a (φ (ψ n)))] with y hy hz
    exact ⟨hy, by simpa only [hΦ] using hz⟩
  filter_upwards [hsrc,htgt,hsections,ae_memLp_two_section μ ν F,
    ae_memLp_two_section P ν (Φ F)] with y hsy hty hxy hf hg
  let Fy := hf.toLp (fun x => F (x,y))
  let Gy := hg.toLp (fun ω => (Φ F) (ω,y))
  have hFlim : Filter.Tendsto (fun n => tensorSection μ ν (a (φ (ψ n))) y)
      Filter.atTop (nhds Fy) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hf).mpr
    have hs := hsy.comp hψ.tendsto_atTop
    convert hs using 1
    funext n
    apply eLpNorm_congr_ae
    exact (hxy n).1.sub Filter.EventuallyEq.rfl
  have hGlim : Filter.Tendsto (fun n => T (tensorSection μ ν (a (φ (ψ n))) y))
      Filter.atTop (nhds Gy) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hg).mpr
    convert hty using 1
    funext n
    apply eLpNorm_congr_ae
    exact (hxy n).2.sub Filter.EventuallyEq.rfl
  have heq : T Fy = Gy := tendsto_nhds_unique
    ((T.continuous.tendsto Fy).comp hFlim) hGlim
  refine ⟨Fy,hf.coeFn_toLp,?_⟩
  rw [heq]
  exact hg.coeFn_toLp.symm
/-- X2b. The sectionwise lift `Φ` of a bounded `T`: `(Φ F)(·, y) = T(F(·, y))` for almost every
`y`, and `Φ(f ⊗ 1_B) = T f ⊗ 1_B` for measurable `B`. -/
theorem exists_sectionwise_lift {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P]
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 P) :
    ∃ Φ : Lp ℝ 2 (μ.prod (volume : Measure (ℝ × ℝ))) →L[ℝ]
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
      (∀ F : Lp ℝ 2 (μ.prod (volume : Measure (ℝ × ℝ))),
        ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∃ Fy : Lp ℝ 2 μ,
          ((Fy : α → ℝ) =ᵐ[μ] fun u => (F : α × (ℝ × ℝ) → ℝ) (u, y)) ∧
          ((fun ω => (Φ F : Ω × (ℝ × ℝ) → ℝ) (ω, y)) =ᵐ[P] (T Fy : Ω → ℝ))) ∧
      ∀ (f : Lp ℝ 2 μ) (B : Set (ℝ × ℝ)), MeasurableSet B →
        ∀ F : Lp ℝ 2 (μ.prod (volume : Measure (ℝ × ℝ))),
          (F : α × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod (volume : Measure (ℝ × ℝ))]
            (fun q => (f : α → ℝ) q.1 * B.indicator (fun _ => (1 : ℝ)) q.2) →
          (Φ F : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
            fun q => (T f : Ω → ℝ) q.1 * B.indicator (fun _ => (1 : ℝ)) q.2 := by

  classical
  let ν := (volume : Measure (ℝ × ℝ))
  let e := tensorMap μ ν
  let g := imageTensorMap μ ν P T
  let Φ := g.extendOfNorm e
  have hd : DenseRange e := tensor_dense μ ν
  have hb : ∃ C : ℝ, ∀ a, ‖g a‖ ≤ C * ‖e a‖ :=
    ⟨‖T‖,tensor_norm_bound μ ν P T⟩
  have hΦ (a) : Φ (tensorMap μ ν a) = imageTensorMap μ ν P T a :=
    LinearMap.extendOfNorm_eq hd hb a
  have hs := lift_on_limit μ ν P T Φ hΦ
  refine ⟨Φ,hs,?_⟩
  intro f B hB F hF
  have hm : MeasurableSet {q : Ω × (ℝ × ℝ) |
      (Φ F) q = (T f) q.1 * B.indicator (fun _ => (1 : ℝ)) q.2} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable (Φ F)).measurable
      (((Lp.stronglyMeasurable (T f)).measurable.comp measurable_fst).mul
        ((measurable_const.indicator hB).comp measurable_snd))
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm hm).mpr
  filter_upwards [hs F,section_ae μ ν hF] with y hy hfy
  obtain ⟨Fy,hFy,hout⟩ := hy
  let c := B.indicator (fun _ => (1 : ℝ)) y
  have he : Fy = c • f := by
    apply Lp.ext
    filter_upwards [hFy,hfy,Lp.coeFn_smul c f] with x hx hfx hcx
    rw [hx,hfx,hcx]
    change f x * c = c * f x
    ring
  have hT : T Fy = c • T f := by rw [he,map_smul]
  rw [hT] at hout
  filter_upwards [hout,Lp.coeFn_smul c (T f)] with ω hω hcω
  rw [hω,hcω]
  change c * (T f) ω = (T f) ω * c
  ring

end

end GreensCDRP

end
