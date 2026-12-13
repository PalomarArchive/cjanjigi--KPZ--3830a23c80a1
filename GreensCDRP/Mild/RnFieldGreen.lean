module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.Mild.Indistinguishable
import GreensCDRP.Mild.Uniqueness
import GreensCDRP.Noise.FiltrationCompatible
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.WalshChaos.RnFieldMeasurable
import GreensCDRP.WalshChaos.RnFieldIntegrand
import GreensCDRP.External.Provider.WalshIntegralExistsUnique
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Run 092 item si_V7_field: the field times the heat kernel solves `eq:Greens`

Ordinary helper, not a frozen statement: it has exactly the type of the frozen A4
`GreensCDRP.greenFunction_mild_characterization` under a distinct name, so that the A5 provider can
use it without importing the draft anchor or its provider. The frozen A4 is part (vi) of
`thm:rnreg` of arXiv:2208.11255v3 (lines 237–242), a separate theorem in the strong form (author decision, Run 032, item 4). For `β ≠ 0` (as printed; author
decision, Run 035, 2026-10-14, "questions after plan revision 2.1", item 2), the process
`ρ(t − s, x − y) 𝒵̃_β(t,x | s,y)` is itself a mild solution of `eq:Greens` (lines 194–197) for
the natural filtration `𝓕^W` of line 191, and it is the unique one up to modification, and up to
indistinguishability among the solutions that are almost surely continuous on `(s,∞) × ℝ`. The
field `𝒵̃` is any continuous modification of the chaos series (author decision, Run 032,
item 3). The class of solutions is `IsMildSolution`, the class decided by the author in place of
the printed "moment hypotheses of Lemma `lem:fixGreen`" (Run 035, 2026-10-13, "after the two plan
reviews", item 2): jointly measurable, adapted `U` whose integrand
`1_{(s,t)}(r) ρ(t − r, x − z) U(r,z)` lies in the L² Walsh domain (in particular
`E∫∫ρ²U² < ∞`). The probability space need not be complete (the same entry, item 1).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

private theorem continuousOn_heat_mul_field {Ω : Type*}
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (ω : Ω) (s y β : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => if h : s < p.1 then
      heat (p.1 - s) (p.2 - y) * Z ω (⟨(s, y, p.1, p.2), h.le⟩, β) else 0)
      (Set.Ioi s ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) =>
      if h : s < p.1.1 then
        heat (p.1.1 - s) (p.1.2 - y) * Z ω (⟨(s, y, p.1.1, p.1.2), h.le⟩, β)
      else 0) = fun p =>
      (Real.sqrt (2 * Real.pi * (p.1.1 - s)))⁻¹ *
        Real.exp (-(p.1.2 - y) ^ 2 / (2 * (p.1.1 - s))) *
        Z ω (⟨(s, y, p.1.1, p.1.2), p.2.1.le⟩, β) := by
    funext p
    delta heat
    split
    · rw [Set.indicator_of_mem
        (show p.1.1 - s ∈ Set.Ioi 0 from sub_pos.2 p.2.1), mul_one]
    · rename_i h
      exact (h p.2.1).elim
  change Continuous (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) =>
    if h : s < p.1.1 then
      heat (p.1.1 - s) (p.1.2 - y) * Z ω (⟨(s, y, p.1.1, p.1.2), h.le⟩, β) else 0)
  rw [heq]
  refine Continuous.mul ?_ ((Z ω).continuous.comp ?_)
  · have hd : ∀ p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)),
        2 * (p.1.1 - s) ≠ 0 := fun p =>
      mul_ne_zero (by norm_num) (sub_pos.2 p.2.1).ne'
    have hs : ∀ p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)),
        Real.sqrt (2 * Real.pi * (p.1.1 - s)) ≠ 0 := fun p => by
      exact (Real.sqrt_pos.2 (mul_pos
        (mul_pos (by norm_num) Real.pi_pos) (sub_pos.2 p.2.1))).ne'
    exact ((Real.continuous_sqrt.comp (by fun_prop)).inv₀ hs).mul
      (Real.continuous_exp.comp (((by fun_prop : Continuous
        (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) => -(p.1.2 - y) ^ 2))).div
        (by fun_prop) hd))
  · fun_prop

/-- `thm:rnreg` (vi) of arXiv:2208.11255v3 (lines 237–242), strong form. Let `W` be a white noise
on a probability space and `Z` a continuous modification of the normalized chaos series `𝒵`.
Fix `s, y ∈ ℝ` and `β ≠ 0`. Then, with `J₀(t,x) = ρ(t − s, x − y)` and the filtration
`(𝓕^W_{s,t})_{t ≥ s}`:
(a) every `U` with `U(t,x) = ρ(t − s, x − y) Z((s, y, t, x), β)` for `t > s` is a mild solution
  of `eq:Greens` (lines 194–197) in the class `IsMildSolution`;
(b) every mild solution `U` in that class is a modification of it: for all `t > s` and `x`,
  `U(t,x) = ρ(t − s, x − y) Z((s, y, t, x), β)` almost surely;
(c) every mild solution `U` in that class whose paths are almost surely continuous on
  `(s,∞) × ℝ` is indistinguishable from it: almost surely, for all `t > s` and `x`,
  `U(t,x) = ρ(t − s, x − y) Z((s, y, t, x), β)`. -/
theorem isRnField_mildGreen :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ s y β : ℝ, β ≠ 0 →
      (∀ U : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
          U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) →
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U →
        ∀ (t : ℝ) (h : s < t) (x : ℝ),
          U t x =ᵐ[P] fun ω => heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U →
        (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) →
        ∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ),
          U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) :=
  by
    intro Ω _ P _ W hW Z hZ s y β hβ
    have hG := isNoiseCompatible_noiseFiltration_of_isWhiteNoise Ω P W hW s
    obtain ⟨J, hJ, -⟩ := GreensCDRP.Provider.existsUnique_isWalshIntegral Ω P W hW s
      (noiseFiltration P W s) hG
    have hsol : ∀ U : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
          U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) →
        IsMildSolution P W s (noiseFiltration P W s) β
          (fun t x _ => heat (t - s) (x - y)) U := by
      intro U hU
      refine ⟨?_, ?_, J, hJ, ?_⟩
      · have heq : (fun q : Ω × Set.Ioi s × ℝ => U q.2.1 q.2.2 q.1) =
            fun q => heat ((q.2.1 : ℝ) - s) (q.2.2 - y) *
              Z q.1 (⟨(s, y, q.2.1, q.2.2), q.2.1.2.le⟩, β) := by
          funext q
          exact hU q.2.1 q.2.1.2 q.2.2 q.1
        rw [heq]
        exact (measurable_heat.comp
          (f := fun q : Ω × Set.Ioi s × ℝ => ((q.2.1 : ℝ) - s, q.2.2 - y))
          (by fun_prop)).mul (measurable_field_Ioi Z hZ.1 s y β)
      · intro t ht x
        have heq : U t x = fun ω =>
            heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), ht.le⟩, β) := by
          funext ω
          exact hU t ht x ω
        rw [heq]
        exact measurable_const.mul
          ((measurable_noiseSigma_rnField_apply P W Z hZ s y t x β ht).mono
            (noiseSigma_le_noiseFiltration P W s t ht) le_rfl)
      · intro t ht x
        obtain ⟨X, hX, hXe⟩ := exists_walshDomain_heat_mul_rnField P W Z hZ s
          (noiseFiltration P W s) hG J hJ y β hβ t x ht
        refine ⟨X, hX.trans (Filter.Eventually.of_forall ?_), ?_⟩
        · intro p
          dsimp only
          by_cases hr : s < p.2.1
          · simp only [hr, ↓reduceDIte, hU p.2.1 hr p.2.2 p.1]
          · rw [Set.indicator_of_notMem (fun h => hr h.1)]
            simp only [zero_mul]
        · have heq : U t x =ᵐ[P] fun ω =>
              heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), ht.le⟩, β) :=
            Filter.Eventually.of_forall (fun ω => hU t ht x ω)
          exact heq.trans hXe
    let F : ℝ → ℝ → Ω → ℝ := fun t x ω => if h : s < t then
      heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β) else 0
    have hF : ∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
        F t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β) := by
      intro t h x ω
      simp only [F, h, ↓reduceDIte]
    have hFm := hsol F hF
    have hFc : ∀ ω : Ω,
        ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ) :=
      fun ω => continuousOn_heat_mul_field Z ω s y β
    refine ⟨hsol, ?_, ?_⟩
    · intro U hU t ht x
      exact (isMildSolution_ae_eq P W s (noiseFiltration P W s) β
        (fun t x _ => heat (t - s) (x - y)) U F hU hFm t ht x).trans
        (Filter.Eventually.of_forall (fun ω => hF t ht x ω))
    · intro U hU hUc
      have heq := ae_forall_eq_of_modification P s U F
        (isMildSolution_ae_eq P W s (noiseFiltration P W s) β
          (fun t x _ => heat (t - s) (x - y)) U F hU hFm)
        hUc (Filter.Eventually.of_forall hFc)
      filter_upwards [heq] with ω hω
      intro t ht x
      exact (hω t ht x).trans (hF t ht x ω)

end GreensCDRP

end
