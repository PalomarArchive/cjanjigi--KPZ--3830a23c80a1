module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Representatives of L²-valued integrals; [BI-6.1]. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

namespace GaussianAnalysis

/-- Split the first coordinate of a finite-dimensional Bochner integral;
this is the finite-product Fubini step in [BI-6.1]. -/
theorem integral_piFin_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (g : (Fin (m + 1) → ℝ) → E) (hg : Integrable g) :
    (∫ v, g v) = ∫ a : ℝ, ∫ u : Fin m → ℝ, g (Fin.cons a u) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
  have hident : (fun q : ℝ × (Fin m → ℝ) => g (Fin.cons q.1 q.2)) =
      g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm := by
    funext q
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk, cast_eq]
  have hi : Integrable (fun q : ℝ × (Fin m → ℝ) => g (Fin.cons q.1 q.2))
      (volume.prod volume) := by
    rw [hident]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hg
  rw [← integral_prod _ hi, hident]
  exact (hmp.integral_comp' g).symm

/-- An integrable L²-valued average agrees almost everywhere with the scalar
average of a jointly measurable representative; [BI-6.1]. -/
theorem integral_l2_coeFn {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (ρ : Measure A) (ν : Measure X) [SigmaFinite ρ] [SigmaFinite ν]
    (F : A → Lp ℝ 2 ν) (H : A × X → ℝ) (hF : Integrable F ρ)
    (hH : StronglyMeasurable H) (hrep : ∀ a, (F a : X → ℝ) =ᵐ[ν] fun x => H (a, x)) :
    ∀ᵐ x ∂ν, Integrable (fun a => H (a, x)) ρ ∧
      (∫ a, F a ∂ρ) x = ∫ a, H (a, x) ∂ρ := by
  -- Restrict to finite-measure sets and use Cauchy–Schwarz for absolute integrability.
  have hlocal (s : Set X) (hs : MeasurableSet s) (hνs : ν s < (∞ : ℝ≥0∞)) :
      Integrable H (ρ.prod (ν.restrict s)) := by
    let I : Lp ℝ 2 ν := indicatorConstLp 2 hs hνs.ne 1
    have hsection (a : A) : Integrable (fun x => H (a, x)) (ν.restrict s) :=
      (integrableOn_Lp_of_measure_ne_top (F a) (by norm_num) hνs.ne).congr
        (ae_restrict_of_ae (hrep a))
    apply (integrable_prod_iff hH.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hsection, ?_⟩
    apply (hF.norm.const_mul ‖I‖).mono'
      hH.norm.integral_prod_right'.aestronglyMeasurable
    exact Eventually.of_forall fun a => by
      let g := (Lp.memLp (F a)).norm.toLp (fun x => ‖F a x‖)
      have hg : ‖g‖ = ‖F a‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
        exact Lp.aestronglyMeasurable _
      have heq : (∫ x in s, ‖H (a, x)‖ ∂ν) = inner ℝ I g := by
        rw [L2.inner_indicatorConstLp_one hs hνs.ne]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (hrep a),
          ae_restrict_of_ae (Lp.memLp (F a)).norm.coeFn_toLp] with x hx hgx
        rw [hgx, hx]
      rw [heq, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm I g).trans_eq (by rw [hg])
  -- Test against finite-measure indicators to identify the vector integral.
  have heq : (fun x => (∫ a, F a ∂ρ) x) =ᵐ[ν] fun x => ∫ a, H (a, x) ∂ρ := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    · intro s _ hs
      exact integrableOn_Lp_of_measure_ne_top _ (by norm_num) hs.ne
    · intro s hs hνs
      exact (hlocal s hs hνs).integral_prod_right
    · intro s hs hνs
      let I : Lp ℝ 2 ν := indicatorConstLp 2 hs hνs.ne 1
      have hcomm := (innerSL ℝ I).integral_comp_comm hF
      dsimp only [I] at hcomm
      have hinner : (∫ x in s, (∫ a, F a ∂ρ) x ∂ν) = ∫ a, (∫ x in s, F a x ∂ν) ∂ρ := by
        simpa only [innerSL_apply_apply, L2.inner_indicatorConstLp_one hs hνs.ne] using hcomm.symm
      rw [hinner, ← integral_integral_swap (f := fun a x => H (a, x)) (hlocal s hs hνs)]
      apply integral_congr_ae
      exact Eventually.of_forall fun a => integral_congr_ae (ae_restrict_of_ae (hrep a))
  -- A countable finite-measure cover gives scalar integrability almost everywhere.
  have hint : ∀ᵐ x ∂ν, Integrable (fun a => H (a, x)) ρ := by
    rw [← Measure.restrict_univ (μ := ν), ← iUnion_spanningSets ν,
      ae_restrict_iUnion_iff]
    intro k
    exact (hlocal (spanningSets ν k) (measurableSet_spanningSets ν k)
      (measure_spanningSets_lt_top ν k)).prod_left_ae
  exact hint.and heq


end GaussianAnalysis

end
