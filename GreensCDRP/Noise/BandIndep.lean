module

public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic

import GreensCDRP.Noise.SigmaBasic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# Noise in adjacent time bands is independent

Interface of helper item W2 (Run 035 plan revision 2.1, §4.2): for a white noise and extended
reals `a < b` with `b` real, including `a = -∞`, the σ-algebras `𝓕^{W,0}_{a,b}` and
`𝓕^{W,0}_{b,∞}` are independent. The bands meet only in the null set `{b} × ℝ`.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

/-- W2: `𝓕^{W,0}_{a,b}` is independent of `𝓕^{W,0}_{b,∞}`, for extended `a < b`, `b` real. -/
theorem indep_noiseSigma_noiseSigma_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (a : EReal) (b : ℝ) (hab : a < (b : EReal)) :
    Indep (noiseSigma P W a (b : EReal) hab)
      (noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)) P := by
  -- The two bands are orthogonal: they meet in the null set `{b} × ℝ`.
  have horth : ∀ f ∈ timeBandL2 a (b : EReal) hab,
      ∀ g ∈ timeBandL2 (b : EReal) ⊤ (EReal.coe_lt_top b), inner ℝ f g = 0 := by
    intro f hf g hg
    have hnull : (volume : Measure (ℝ × ℝ)) ({b} ×ˢ Set.univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have hne : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ ({b} ×ˢ Set.univ : Set (ℝ × ℝ)) :=
      measure_eq_zero_iff_ae_notMem.1 hnull
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    simp only [timeBandL2, Set.mem_ofPred_eq] at hf hg
    filter_upwards [hf, hg, hne] with p hfp hgp hp
    have hpb : p.1 ≠ b := fun h => hp ⟨h, Set.mem_univ _⟩
    rcases lt_or_gt_of_ne hpb with h | h
    · rw [hgp fun hmem => absurd (EReal.coe_le_coe_iff.1 hmem.1) (not_le.2 h)]
      simp
    · rw [hfp fun hmem => absurd (EReal.coe_le_coe_iff.1 hmem.2) (not_le.2 h)]
      simp
  -- The noise values on the two bands, as two jointly Gaussian processes.
  let X : timeBandL2 a (b : EReal) hab → Ω → ℝ := fun f => W f
  let Y : timeBandL2 (b : EReal) ⊤ (EReal.coe_lt_top b) → Ω → ℝ := fun g => W g
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    have h := hW.2.1.comp_right
      (Sum.elim (fun f : timeBandL2 a (b : EReal) hab => (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (fun g : timeBandL2 (b : EReal) ⊤ (EReal.coe_lt_top b) =>
          (g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))))
    have hfun : W ∘ Sum.elim
        (fun f : timeBandL2 a (b : EReal) hab => (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (fun g : timeBandL2 (b : EReal) ⊤ (EReal.coe_lt_top b) =>
          (g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) = Sum.elim X Y := by
      funext i
      cases i <;> rfl
    rwa [hfun] at h
  have hcov : ∀ f g, cov[X f, Y g; P] = 0 := by
    intro f g
    have e1 : ∫ ω, X f ω ∂P = 0 := (hW.2.2.1 f).2
    have e2 : ∫ ω, Y g ω ∂P = 0 := (hW.2.2.1 g).2
    have e3 : ∫ ω, (X f * Y g) ω ∂P = 0 := (hW.2.2.2.2 f g).2.trans (horth f f.2 g g.2)
    rw [covariance_eq_sub (hW.2.1.hasGaussianLaw_eval _).memLp_two
      (hW.2.1.hasGaussianLaw_eval _).memLp_two, e1, e2, e3, mul_zero, sub_zero]
  have hind := hXY.indepFun_of_covariance_eq_zero (fun f => (hW.1 f).aemeasurable)
    (fun g => (hW.1 g).aemeasurable) hcov
  rw [IndepFun_iff_Indep] at hind
  have h1 : MeasurableSpace.comap (fun ω (f : timeBandL2 a (b : EReal) hab) => X f ω)
      MeasurableSpace.pi =
      ⨆ f ∈ timeBandL2 a (b : EReal) hab, MeasurableSpace.comap (W f) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, ← iSup_subtype'']
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  have h2 : MeasurableSpace.comap
      (fun ω (g : timeBandL2 (b : EReal) ⊤ (EReal.coe_lt_top b)) => Y g ω) MeasurableSpace.pi =
      ⨆ g ∈ timeBandL2 (b : EReal) ⊤ (EReal.coe_lt_top b),
        MeasurableSpace.comap (W g) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, ← iSup_subtype'']
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  rw [h1, h2] at hind
  unfold noiseSigma
  exact indep_sup_nullSigmaAlgebra_right P (indep_sup_nullSigmaAlgebra P hind)


end GreensCDRP

end
