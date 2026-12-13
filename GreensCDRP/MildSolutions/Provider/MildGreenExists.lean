module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Mild.Indistinguishable
import GreensCDRP.Mild.RnFieldGreen
import GreensCDRP.Mild.SecondMoment
import GreensCDRP.Mild.Uniqueness
import GreensCDRP.Noise.FiltrationCompatible
import GreensCDRP.WalshChaos.NoiseMeasurableField
import GreensCDRP.External.Provider.WalshIntegralExistsUnique
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Provider for MildGreenExists

The frozen statement imports this provider module.
The corresponding theorem is to be proved here.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

private theorem continuousOn_heat_kernel (s y : ℝ) :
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
    rw [Set.indicator_of_mem
      (show p.1.1 - s ∈ Set.Ioi 0 from sub_pos.2 p.2.1), mul_one]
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

private theorem heat_pos {τ : ℝ} (ξ : ℝ) (hτ : 0 < τ) : 0 < heat τ ξ := by
  delta heat
  rw [Set.indicator_of_mem (Set.mem_Ioi.2 hτ), mul_one]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)

/-- `lem:fixGreen` of arXiv:2208.11255v3 (lines 1965–1967). Let `W` be a white noise on a
probability space. For all `s, y, β ∈ ℝ` there is a process `U`, with `J₀(t,x) = ρ(t − s, x − y)`
and the filtration `(𝓕^W_{s,t})_{t ≥ s}`, such that:
* `U` is a mild solution of `eq:Greens` (lines 194–197) in the class `IsMildSolution`;
* for every `ω`, `(t, x) ↦ U(t,x)(ω)` is continuous on `(s,∞) × ℝ`;
* every mild solution `U'` in that class is a modification of `U` (for all `t > s` and `x`,
  `U'(t,x) = U(t,x)` almost surely), and if the paths of `U'` are almost surely continuous on
  `(s,∞) × ℝ`, then `U'` and `U` are indistinguishable;
* for one family `(I_k)` of multiple Wiener–Itô integrals, at each `t > s` and `x`,
  `U(t,x) = ρ(t − s, y − x) + ∑_{k=1}^∞ β^k I_k(ρ_k(· | s,y; t,x))` almost surely, the series
  converging in `L²(Ω, 𝓕, ℙ)` (`eq:SHEchaos`, lines 204–209). -/
theorem exists_continuous_mild_greenFunction :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ s y β : ℝ, ∃ U : ℝ → ℝ → Ω → ℝ,
      IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U ∧
      (∀ ω : Ω, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) ∧
      (∀ U' : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U' →
        (∀ (t : ℝ), s < t → ∀ x : ℝ, U' t x =ᵐ[P] U t x) ∧
        ((∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U' p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) →
          ∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ x : ℝ, U' t x ω = U t x ω)) ∧
      ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
        ∀ (t : ℝ), s < t → ∀ x : ℝ, ∃ V : Lp ℝ 2 P,
          HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q) V ∧
          U t x =ᵐ[P] fun ω => heat (t - s) (y - x) + V ω :=
  by
    intro Ω _ P _ W hW s y β
    obtain ⟨Z, hZ, -⟩ := exists_isRnField_noise_measurable P W hW
    let U : ℝ → ℝ → Ω → ℝ := fun t x ω => if β = 0 then heat (t - s) (x - y) else
      if h : s < t then heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β) else 0
    have hUc : ∀ ω : Ω,
        ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ) := by
      intro ω
      by_cases hβ : β = 0
      · simpa only [U, hβ, ↓reduceIte] using continuousOn_heat_kernel s y
      · rw [continuousOn_iff_continuous_domRestrict]
        have heq : (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) =>
            U p.1.1 p.1.2 ω) = fun p => heat (p.1.1 - s) (p.1.2 - y) *
            Z ω (⟨(s, y, p.1.1, p.1.2), p.2.1.le⟩, β) := by
          funext p
          simp only [U, hβ, ↓reduceIte]
          split
          · rfl
          · rename_i hp
            exact (hp p.2.1).elim
        change Continuous (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) => U p.1.1 p.1.2 ω)
        rw [heq]
        exact (continuousOn_iff_continuous_domRestrict.1 (continuousOn_heat_kernel s y)).mul
          ((Z ω).continuous.comp (by fun_prop))
    have hUs : IsMildSolution P W s (noiseFiltration P W s) β
        (fun t x _ => heat (t - s) (x - y)) U := by
      by_cases hβ : β = 0
      · have hU0 : U = fun t x (_ : Ω) => heat (t - s) (x - y) := by
          funext t x ω
          simp only [U, hβ, ↓reduceIte]
        rw [hβ, hU0]
        have hG := isNoiseCompatible_noiseFiltration_of_isWhiteNoise Ω P W hW s
        obtain ⟨J, hJ, -⟩ := GreensCDRP.Provider.existsUnique_isWalshIntegral Ω P W hW s
          (noiseFiltration P W s) hG
        refine ⟨?_, ?_, J, hJ, ?_⟩
        · change Measurable (fun q : Ω × Set.Ioi s × ℝ =>
            heat ((q.2.1 : ℝ) - s) (q.2.2 - y))
          exact measurable_heat.comp (f := fun q : Ω × Set.Ioi s × ℝ =>
            ((q.2.1 : ℝ) - s, q.2.2 - y)) (by fun_prop)
        · intro t ht x
          exact measurable_const
        · intro t ht x
          have hμ : ∫⁻ a, ENNReal.ofReal (heat (t - s) (x - a)) ∂Measure.dirac y < ⊤ := by
            rw [lintegral_dirac]
            exact ENNReal.ofReal_lt_top
          obtain ⟨-, X, hX⟩ := exists_walshDomain_heat_mul_integral_heat P W hW s
            (noiseFiltration P W s) J hJ (Measure.dirac y) t x hμ
          refine ⟨X, ?_, ?_⟩
          · filter_upwards [hX] with p hp
            simpa only [integral_dirac] using hp
          · exact Filter.Eventually.of_forall (fun ω => by
              simp only [zero_mul, add_zero])
      · exact (isRnField_mildGreen Ω P W hW Z hZ s y β hβ).1 U
          (fun t ht x ω => by simp only [U, hβ, ↓reduceIte, ht, ↓reduceDIte])
    refine ⟨U, hUs, hUc, ?_, ?_⟩
    · intro U' hU'
      have heq := isMildSolution_ae_eq P W s (noiseFiltration P W s) β
        (fun t x _ => heat (t - s) (x - y)) U' U hU' hUs
      exact ⟨heq, fun hU'c => ae_forall_eq_of_modification P s U' U heq hU'c
        (Filter.Eventually.of_forall hUc)⟩
    · obtain ⟨I, hI, hpt⟩ := hZ.2
      refine ⟨I, hI, ?_⟩
      intro t ht x
      obtain ⟨V, hVc, hZV⟩ := (hpt s y t x β ht.le).1 ht
      obtain ⟨g, hg, hconv⟩ := hVc
      have hheat := (heat_pos (x - y) (sub_pos.2 ht)).ne'
      refine ⟨heat (t - s) (x - y) • V, ?_, ?_⟩
      · refine ⟨fun k => heat (t - s) (x - y) • g k, ?_, ?_⟩
        · intro k hk
          filter_upwards [hg k hk, Lp.coeFn_smul (heat (t - s) (x - y)) (g k)]
            with q hq hq'
          rw [hq', Pi.smul_apply, hq, smul_eq_mul]
          field_simp [hheat]
        · refine (hconv.const_smul (heat (t - s) (x - y))).congr fun n => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, smul_comm]
      · have hfield : U t x =ᵐ[P] fun ω =>
            heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), ht.le⟩, β) := by
          by_cases hβ : β = 0
          · filter_upwards [(hpt s y t x β ht.le).2.2 hβ] with ω hω
            have hω0 : Z ω (⟨(s, y, t, x), ht.le⟩, 0) = 1 := by
              simpa only [hβ] using hω
            simp only [U, hβ, ↓reduceIte, hω0, mul_one]
          · exact Filter.Eventually.of_forall (fun ω => by
              simp only [U, hβ, ↓reduceIte, ht, ↓reduceDIte])
        have hsym : heat (t - s) (y - x) = heat (t - s) (x - y) := by
          delta heat
          rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]
        filter_upwards [hfield, hZV, Lp.coeFn_smul (heat (t - s) (x - y)) V]
          with ω h1 h2 h3
        rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, hsym]
        ring

end GreensCDRP.Provider

end
