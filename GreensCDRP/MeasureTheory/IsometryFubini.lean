module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.MeasureTheory.MinkowskiIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# F2: stochastic Fubini by duality

Interface of helper item F2 (Run 035 plan, revision 2.1, §2.2 and §4.5; proof deviation PD2).
Let `D` be a closed subspace of `L²(ℙ ⊗ dr dz)` and `J : D → L²(ℙ)` a linear isometry. Let
`F(y, ·)` be a jointly measurable family which for `μ`-almost every `y` represents an element
`X_y ∈ D`, and `Ψ(y, ·)` a jointly measurable version of `J X_y`. Under the `L¹` condition
`∫ ‖F(y, ·)‖_{L²} μ(dy) < ∞`, the function `q ↦ ∫ F(y, q) μ(dy)` represents an element `X ∈ D`
and `J X = ∫ Ψ(y, ·) μ(dy)` almost surely. The Bochner integrals come with the almost-everywhere
integrability of their integrands. No `L²`-valued Bochner integral and no truncation are used.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

private theorem l2_formula {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν = (∫⁻ q, ‖f q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf

private theorem scalar_integral_l2 {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure ℝ) [SigmaFinite μ]
    (f : ℝ → α → ℝ) (hf : Measurable (Function.uncurry f))
    (ha : ∫⁻ y, (∫⁻ q, ‖f y q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) ∂μ < ⊤) :
    (∀ᵐ q ∂ν, Integrable (fun y => f y q) μ) ∧
      MemLp (fun q => ∫ y, f y q ∂μ) 2 ν := by
  have hb := (rpow_lintegral_sq_lintegral_le μ ν (fun y q => ‖f y q‖ₑ) hf.enorm).trans_lt ha
  have hs : ∫⁻ q, (∫⁻ y, ‖f y q‖ₑ ∂μ) ^ 2 ∂ν < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hb
  have hm : Measurable (fun q => (∫⁻ y, ‖f y q‖ₑ ∂μ) ^ 2) :=
    hf.enorm.lintegral_prod_left'.pow_const 2
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_lt_top hm hs.ne] with q hq
    refine ⟨(hf.comp measurable_prodMk_right).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [ENNReal.pow_lt_top_iff, OfNat.ofNat_ne_zero, or_false] using hq
  · have hsm : StronglyMeasurable (fun q => ∫ y, f y q ∂μ) :=
      hf.stronglyMeasurable.integral_prod_left (μ := μ)
    rw [memLp_iff, l2_formula hsm.aestronglyMeasurable]
    exact (ENNReal.rpow_le_rpow (lintegral_mono fun q =>
      pow_le_pow_left₀ zero_le (enorm_integral_le_lintegral_enorm (fun y => f y q)) 2)
      (by norm_num)).trans_lt hb

private theorem scalar_pair_integrable {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure ℝ) [SigmaFinite μ]
    (f : ℝ → α → ℝ) (hf : Measurable (Function.uncurry f))
    (ha : ∫⁻ y, (∫⁻ q, ‖f y q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) ∂μ < ⊤)
    (H : Lp ℝ 2 ν) : Integrable (fun p : ℝ × α => f p.1 p.2 * H p.2) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × α => f p.1 p.2 * H p.2) (μ.prod ν) :=
    hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable H).comp_snd
  refine ⟨hm, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [lintegral_prod _ hm.enorm]
  have hbound (y : ℝ) : (∫⁻ q, ‖f y q * H q‖ₑ ∂ν) ≤
      (∫⁻ q, ‖f y q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) * ‖H‖ₑ := by
    have hfy : Measurable (f y) := hf.comp (measurable_prodMk_left (x := y))
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      hfy.enorm.aemeasurable (Lp.aestronglyMeasurable H).enorm
    simpa only [Pi.mul_apply, enorm_mul, ENNReal.rpow_two,
      ← l2_formula (Lp.aestronglyMeasurable H), ← Lp.enorm_def] using hh
  calc
    _ ≤ ∫⁻ y, (∫⁻ q, ‖f y q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) * ‖H‖ₑ ∂μ :=
      lintegral_mono hbound
    _ = (∫⁻ y, (∫⁻ q, ‖f y q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) ∂μ) * ‖H‖ₑ :=
      lintegral_mul_const _ ((hf.enorm.pow_const 2).lintegral_prod_right'.pow_const _)
    _ < ⊤ := ENNReal.mul_lt_top ha (by finiteness)

private theorem scalar_pair_eq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure ℝ) [SigmaFinite μ]
    (f : ℝ → α → ℝ) (hf : Measurable (Function.uncurry f))
    (ha : ∫⁻ y, (∫⁻ q, ‖f y q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) ∂μ < ⊤)
    (hi : MemLp (fun q => ∫ y, f y q ∂μ) 2 ν) (H : Lp ℝ 2 ν) :
    inner ℝ (hi.toLp _) H = ∫ y, ∫ q, f y q * H q ∂ν ∂μ := by
  rw [L2.inner_def]
  calc
    _ = ∫ q, (∫ y, f y q ∂μ) * H q ∂ν := by
      apply integral_congr_ae
      filter_upwards [hi.coeFn_toLp] with q hq
      simp only [Real.inner_apply, hq]
    _ = ∫ q, ∫ y, f y q * H q ∂μ ∂ν := by
      simp only [integral_mul_const]
    _ = _ := (integral_integral_swap (scalar_pair_integrable ν μ f hf ha H)).symm

private theorem pair_section {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : α → ℝ) (X H : Lp ℝ 2 ν) (hX : (X : α → ℝ) =ᵐ[ν] f) :
    (∫ q, f q * H q ∂ν) = inner ℝ X H := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hX] with q hq
  simp only [Real.inner_apply, hq]

/-- Under the `L¹(L²)` condition in CDRP `lem:uniq`, integrating a family in a closed
subspace stays in that subspace. The scalar sections are integrable almost everywhere. -/
theorem exists_integral_mem_of_isClosed {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SFinite ν] (D : Submodule ℝ (Lp ℝ 2 ν)) (hD : IsClosed (D : Set (Lp ℝ 2 ν)))
    (μ : Measure ℝ) [SigmaFinite μ] (F : ℝ → α → ℝ)
    (hF : Measurable (Function.uncurry F))
    (hFD : ∀ᵐ y ∂μ, ∃ X : D, ((X : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν] F y)
    (hL1 : ∫⁻ y, (∫⁻ q, ‖F y q‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) ∂μ < ⊤) :
    (∀ᵐ q ∂ν, Integrable (fun y => F y q) μ) ∧
      ∃ X : D, ((X : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν] (fun q => ∫ y, F y q ∂μ) := by
  have hc : CompleteSpace D := hD.completeSpace_coe
  -- Minkowski gives an L² class and almost-everywhere scalar integrability.
  obtain ⟨hFi, hFm⟩ := scalar_integral_l2 ν μ F hF hL1
  let Z := hFm.toLp (fun q => ∫ y, F y q ∂μ)
  -- Every vector orthogonal to D pairs to zero with the integrated class.
  have hZD : Z ∈ D := by
    rw [← D.orthogonal_orthogonal]
    apply (Dᗮ.mem_orthogonal' Z).mpr
    intro H hH
    rw [scalar_pair_eq ν μ F hF hL1 hFm H]
    have hz : (fun y => ∫ q, F y q * H q ∂ν) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hFD] with y hy
      obtain ⟨X, hX⟩ := hy
      rw [pair_section ν (F y) X H hX]
      exact D.inner_right_of_mem_orthogonal X.property hH
    rw [integral_congr_ae hz, integral_zero]
  exact ⟨hFi, ⟨Z, hZD⟩, hFm.coeFn_toLp⟩

/-- Stochastic Fubini for a closed subspace and a linear isometry, by duality
(CDRP `lem:uniq`; Walsh 1986, Theorem 2.6). Both scalar integrals are integrable almost
everywhere. -/
theorem exists_integral_mem_of_isometry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : Submodule ℝ (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
    (hD : IsClosed (D : Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))))
    (J : D →ₗᵢ[ℝ] Lp ℝ 2 P) (μ : Measure ℝ) [SigmaFinite μ] (F : ℝ → Ω × (ℝ × ℝ) → ℝ)
    (hF : Measurable (Function.uncurry F)) (Ψ : ℝ → Ω → ℝ)
    (hΨ : Measurable (Function.uncurry Ψ))
    (hFD : ∀ᵐ y ∂μ, ∃ X : D,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] F y ∧ (J X : Ω → ℝ) =ᵐ[P] Ψ y)
    (hL1 : ∫⁻ y, (∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ) ∂μ
      < ⊤) :
    (∀ᵐ q ∂(P.prod (volume : Measure (ℝ × ℝ))), Integrable (fun y => F y q) μ) ∧
      (∀ᵐ ω ∂P, Integrable (fun y => Ψ y ω) μ) ∧
      ∃ X : D, ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] (fun q => ∫ y, F y q ∂μ) ∧
        (J X : Ω → ℝ) =ᵐ[P] fun ω => ∫ y, Ψ y ω ∂μ := by
  classical
  have hc : CompleteSpace D := hD.completeSpace_coe
  -- Isometry identifies the L² norms of the family and its stochastic integrals.
  have hΨL1 : ∫⁻ y, (∫⁻ ω, ‖Ψ y ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) ∂μ < ⊤ := by
    have he : (fun y => (∫⁻ ω, ‖Ψ y ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ)) =ᵐ[μ]
        (fun y => (∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ)) := by
      filter_upwards [hFD] with y hy
      obtain ⟨X, hX, hJX⟩ := hy
      rw [← l2_formula (ν := P) (f := Ψ y)
          (hΨ.comp (measurable_prodMk_left (x := y))).aestronglyMeasurable,
        ← l2_formula (ν := P.prod (volume : Measure (ℝ × ℝ))) (f := F y)
          (hF.comp (measurable_prodMk_left (x := y))).aestronglyMeasurable,
        ← eLpNorm_congr_ae hJX, ← eLpNorm_congr_ae hX,
        ← Lp.enorm_def, ← Lp.enorm_def, J.enorm_map]
      rfl
    rwa [lintegral_congr_ae he]
  obtain ⟨hFi, hFm⟩ := scalar_integral_l2 (P.prod (volume : Measure (ℝ × ℝ))) μ F hF hL1
  obtain ⟨hΨi, hΨm⟩ := scalar_integral_l2 P μ Ψ hΨ hΨL1
  let Z := hFm.toLp (fun q => ∫ y, F y q ∂μ)
  -- The common closed-subspace result supplies the integrated domain element.
  obtain ⟨_, X, hX⟩ := exists_integral_mem_of_isClosed
    (P.prod (volume : Measure (ℝ × ℝ))) D hD μ F hF
    (hFD.mono fun _ ⟨V, hV, _⟩ => ⟨V, hV⟩) hL1
  have hXZ : (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) = Z :=
    Lp.ext (hX.trans hFm.coeFn_toLp.symm)
  -- Pair against arbitrary L² vectors and move J through its adjoint.
  have hJ : J X = hΨm.toLp (fun ω => ∫ y, Ψ y ω ∂μ) := by
    apply ext_inner_right ℝ
    intro Y
    let A := J.toContinuousLinearMap
    let B := ContinuousLinearMap.adjoint A Y
    calc
      inner ℝ (J X) Y = inner ℝ X B := (ContinuousLinearMap.adjoint_inner_right A X Y).symm
      _ = inner ℝ Z (B : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := by
        rw [← hXZ]
        exact D.coe_inner X B
      _ = ∫ y, ∫ q, F y q * (B : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) q
          ∂(P.prod (volume : Measure (ℝ × ℝ))) ∂μ :=
        scalar_pair_eq _ μ F hF hL1 hFm _
      _ = ∫ y, ∫ ω, Ψ y ω * Y ω ∂P ∂μ := by
        apply integral_congr_ae
        filter_upwards [hFD] with y hy
        obtain ⟨V, hV, hJV⟩ := hy
        rw [pair_section _ (F y) V _ hV, pair_section P (Ψ y) (J V) Y hJV]
        exact ContinuousLinearMap.adjoint_inner_right A V Y
      _ = inner ℝ (hΨm.toLp _) Y := (scalar_pair_eq P μ Ψ hΨ hΨL1 hΨm Y).symm
  refine ⟨hFi, hΨi, X, hX, ?_⟩
  rw [hJ]
  exact hΨm.coeFn_toLp

end GreensCDRP

end
