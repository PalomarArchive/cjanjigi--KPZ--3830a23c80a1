module

public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import GreensCDRP.Walsh.GaussianCombination
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# W11: conditionally Gaussian increments

Interface of helper item W11 (Run 035 plan, revision 2.1, §4.2; shape `lintegral_abs_sum_rpow_eq`
of `runs/035/probe-r2.1/shapes.lean.txt`, renamed). Let `m` be a sub-σ-algebra independent of the
noise after `t`, `𝓕^{W,0}_{t,∞}`, let the coefficients `c_i` be `m`-measurable, and let the
`f_i ∈ L_{t,∞}` be pairwise orthogonal. Then, for every real `p`, in `ℝ≥0∞`,

`𝔼|∑ c_i W(f_i)|^p = γ_p^p 𝔼[(∑ c_i² ‖f_i‖²)^{p/2}]`, with `γ_p^p = ∫ |u|^p N(0,1)(du)`.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- W11. Conditionally Gaussian increments, for every real `p` (no `hp`; plan §4.0). -/
theorem lintegral_enorm_sum_mul_rpow_eq_of_indep {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (hm : m ≤ mΩ)
    (t : ℝ) (hind : Indep m (noiseSigma P W (t : EReal) ⊤ (EReal.coe_lt_top t)) P) (n : ℕ)
    (c : Fin n → Ω → ℝ) (hc : ∀ i, Measurable[m] (c i))
    (f : Fin n → Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hf : ∀ i, f i ∈ timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t))
    (horth : Pairwise fun i j => inner ℝ (f i) (f j) = 0) (p : ℝ) :
    ∫⁻ ω, ‖∑ i, c i ω * W (f i) ω‖ₑ ^ p ∂P =
      (∫⁻ u, ‖u‖ₑ ^ p ∂(gaussianReal 0 1)) *
        ∫⁻ ω, ENNReal.ofReal (∑ i, c i ω ^ 2 * ‖f i‖ ^ 2) ^ (p / 2) ∂P := by
  classical
  let C : Ω → (Fin n → ℝ) := fun ω i => c i ω
  let ξ : Ω → (Fin n → ℝ) := fun ω i => W (f i) ω
  have hCm : Measurable[m] C := by
    apply Measurable.of_comap_le
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp]
    exact (hc i).comap_le
  have hC : Measurable C := hCm.mono hm le_rfl
  have hξ : Measurable ξ := measurable_pi_iff.mpr (fun i => hW.1 (f i))
  have hξN : Measurable[noiseSigma P W (t : EReal) ⊤ (EReal.coe_lt_top t)] ξ := by
    apply Measurable.of_comap_le
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (W (f i)) inferInstance ≤ _
    unfold noiseSigma
    intro s hs
    apply MeasurableSpace.measurableSet_sup.mpr
    apply MeasurableSpace.GenerateMeasurable.basic
    apply Or.inl
    apply MeasurableSpace.measurableSet_iSup.mpr
    apply MeasurableSpace.GenerateMeasurable.basic
    refine ⟨f i, ?_⟩
    apply MeasurableSpace.measurableSet_iSup.mpr
    exact MeasurableSpace.GenerateMeasurable.basic s ⟨hf i, hs⟩
  have hi : IndepFun C ξ P := (IndepFun_iff_Indep C ξ P).mpr
    (indep_of_indep_of_le hind hCm.comap_le hξN.comap_le)
  let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
    fun z => ‖∑ i, z.1 i * z.2 i‖ₑ ^ p
  have hF : Measurable F := by
    exact (Finset.measurable_sum _ (fun i _ =>
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd))).enorm.pow_const p
  have hnorm (x : Fin n → ℝ) :
      ‖∑ i, x i • f i‖ ^ 2 = ∑ i, x i ^ 2 * ‖f i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq]
      ring
    · intro j hj hji
      rw [horth hji]
      simp
    · simp
  have hinner (x : Fin n → ℝ) :
      (∫⁻ y, F (x, y) ∂P.map ξ) =
        (∫⁻ u, ‖u‖ₑ ^ p ∂gaussianReal 0 1) *
          ENNReal.ofReal (∑ i, x i ^ 2 * ‖f i‖ ^ 2) ^ (p / 2) := by
    have hFx : Measurable (fun y => F (x, y)) :=
      hF.comp (f := fun y => (x, y)) measurable_prodMk_left
    rw [lintegral_map hFx hξ]
    exact (lintegral_enorm_sum_mul_rpow_eq P W hW n x f p).trans (by rw [hnorm])
  have hQ : Measurable (fun x : Fin n → ℝ =>
      ENNReal.ofReal (∑ i, x i ^ 2 * ‖f i‖ ^ 2) ^ (p / 2)) := by
    exact (Finset.measurable_sum _ (fun i _ =>
      ((measurable_pi_apply i).pow_const 2).mul_const _)).ennreal_ofReal.pow_const _
  change (∫⁻ ω, F (C ω, ξ ω) ∂P) = _
  rw [← lintegral_map hF (hC.prodMk hξ), hi.map_prod_eq_prod_map_map hC.aemeasurable hξ.aemeasurable,
    lintegral_prod F hF.aemeasurable]
  simp_rw [hinner]
  rw [lintegral_const_mul _ hQ, lintegral_map hQ hC]


end GreensCDRP

end
