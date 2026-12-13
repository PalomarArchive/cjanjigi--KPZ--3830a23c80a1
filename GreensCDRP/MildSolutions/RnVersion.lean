module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.WalshChaos.RnFieldFiltration
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Setting.Provider.RnFieldMildGreen
import GreensCDRP.Setting.Provider.RnFieldRegular
import GreensCDRP.Chaos.Provider.RnFieldAeEq
import GreensCDRP.Mild.Indistinguishable

public section
namespace GreensCDRP
open MeasureTheory
universe u

private theorem continuousOn_heat_shift (s y : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => heat (p.1 - s) (p.2 - y))
      (Set.Ioi s ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) =>
    heat (p.1.1 - s) (p.1.2 - y))
  have heq : (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) =>
      heat (p.1.1 - s) (p.1.2 - y)) = fun p =>
      (Real.sqrt (2 * Real.pi * (p.1.1 - s)))⁻¹ *
        Real.exp (-(p.1.2 - y) ^ 2 / (2 * (p.1.1 - s))) := by
    funext p
    delta heat
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 (sub_pos.2 p.2.1)), mul_one]
  rw [heq]
  have hd : ∀ p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)), 2 * (p.1.1 - s) ≠ 0 :=
    fun p => mul_ne_zero (by norm_num) (sub_pos.2 p.2.1).ne'
  have hs : ∀ p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)),
      Real.sqrt (2 * Real.pi * (p.1.1 - s)) ≠ 0 := fun p =>
    (Real.sqrt_pos.2 (mul_pos
      (mul_pos (by norm_num) Real.pi_pos) (sub_pos.2 p.2.1))).ne'
  exact ((Real.continuous_sqrt.comp (by fun_prop)).inv₀ hs).mul
    (Real.continuous_exp.comp (((by fun_prop : Continuous
      (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) => -(p.1.2 - y) ^ 2))).div
      (by fun_prop) hd))

theorem isRnField_noiseFiltration_version :
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      (∀ (s y t x β : ℝ) (h : s ≤ t),
        @Measurable Ω ℝ (noiseFiltration P W s t h) (borel ℝ)
          (fun ω => Z ω (⟨(s, y, t, x), h⟩, β))) ∧
      ∀ s y β : ℝ, ∀ U : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β
          (fun t x _ => heat (t - s) (x - y)) U →
        (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω)
          (Set.Ioi s ×ˢ Set.univ)) →
        ∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ),
          U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β) := by

  intro Ω _ P _ W hW Z hZ
  refine ⟨fun s y t x β h => ?_, fun s y β U hU hUc => ?_⟩
  · rcases h.lt_or_eq with hst | hst
    · -- s < t: the landed FM item, sectioned at (β, x, y).
      have hFM := measurable_noiseFiltration_rnField P W Z hZ s t hst
      exact hFM.comp (f := fun ω : Ω => (ω, (β, x, y))) (@measurable_prodMk_right Ω (ℝ × ℝ × ℝ)
        (noiseFiltration P W s t hst.le) (borel (ℝ × ℝ × ℝ)) (β, x, y))
    · -- s = t: the field is 1 almost surely; absorb the null set.
      subst hst
      have hm : nullSigmaAlgebra P ≤ noiseFiltration P W s s h := by
        unfold noiseFiltration
        exact le_iInf fun a => le_iInf fun b => le_iInf fun ha => le_iInf fun hb =>
          nullSigmaAlgebra_le_noiseSigma P W _ _ _
      obtain ⟨hZm, I, -, hZ'⟩ := hZ
      have h1 : (fun ω => Z ω (⟨(s, y, s, x), h⟩, β)) =ᵐ[P] fun _ => (1 : ℝ) :=
        (hZ' s y s x β h).2.1 rfl
      have hV : Measurable (fun ω => Z ω (⟨(s, y, s, x), h⟩, β)) :=
        (ContinuousMap.measurable_eval _).comp (f := Z) hZm
      exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P hm
        (@measurable_const ℝ Ω _ (noiseFiltration P W s s h) (1 : ℝ)) hV h1
  · by_cases hβ : β = 0
    · -- β = 0: both sides are the heat kernel.
      subst hβ
      obtain ⟨-, -, J, -, hJ⟩ := hU
      have hmod : ∀ t : ℝ, s < t → ∀ x : ℝ,
          U t x =ᵐ[P] (fun _ : ℝ => fun _ : ℝ => fun _ : Ω => heat (t - s) (x - y)) t x := by
        intro t ht x
        obtain ⟨X, -, hX⟩ := hJ t ht x
        filter_upwards [hX] with ω hω
        simpa using hω
      have hheat : ∀ᵐ ω ∂P, ContinuousOn
          (fun p : ℝ × ℝ => (fun t x (_ : Ω) => heat (t - s) (x - y)) p.1 p.2 ω)
          (Set.Ioi s ×ˢ Set.univ) :=
        Filter.Eventually.of_forall fun _ => continuousOn_heat_shift s y
      have hind := ae_forall_eq_of_modification P s U
        (fun t x (_ : Ω) => heat (t - s) (x - y)) hmod hUc hheat
      obtain ⟨Z₀, hZ₀, -, ⟨I, -, V, U', -, hev⟩, -⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField Ω P W hW
      have hEq := GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise Ω P W hW Z Z₀ hZ hZ₀
      filter_upwards [hind, hEq, hev] with ω h1 h2 h3
      intro t ht x
      rw [h1 t ht x, h2, h3.2.2.1 s y t x ht.le, mul_one]
    · -- β ≠ 0: A4 (c) verbatim.
      exact (GreensCDRP.Provider.greenFunction_mild_characterization Ω P W hW Z hZ s y β hβ).2.2 U hU hUc

end GreensCDRP
end
