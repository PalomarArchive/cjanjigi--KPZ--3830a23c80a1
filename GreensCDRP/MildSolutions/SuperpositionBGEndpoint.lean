module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.InitialConditions.DensityInitialLimit
import Mathlib

/-!
# Continuity at the initial time under the BG condition

The endpoint step of `lem:uniq`, using the density limit of `prop:IC:fcont`.
This is helper C25 of PLAN-KMG.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

/-- The density limit of `prop:IC:fcont` extends strict-time continuity to the
initial time, as needed in `lem:uniq`, including nonnegative data that vanish. -/
theorem continuousOn_closed_of_superposition_density_limit_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (s β : ℝ) (f : C(ℝ, ℝ)), (∀ x, 0 ≤ f x) →
        (volume.withDensity (fun x => ENNReal.ofReal (f x))) ∈ icm →
        ∀ V : ℝ → ℝ → ℝ,
          (∀ (t : ℝ) (h : s < t) (x : ℝ),
            V t x = (superposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (f y)))).toReal) →
          (∀ x, V s x = f x) →
          ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Set.Ioi s ×ˢ Set.univ) →
          ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Set.Ici s ×ˢ Set.univ) := by
  intro Ω _ P _ W hW Z hZ
  -- Fix the common density-limit event before choosing the initial datum.
  filter_upwards [isRnField_superposition_density_limit Ω P W hW Z hZ] with ω hlim
  intro s β f hf0 hfμ V hV hVs hcont
  -- ICM supplies the finite Gaussian moment of the same density on both sides.
  have hmoment : (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * f y)) < ∞ := by
    have h := hfμ.2 (1 / 2) (by norm_num)
    rw [lintegral_withDensity_eq_lintegral_mul _ f.continuous.measurable.ennreal_ofReal
      (by fun_prop)] at h
    simpa only [Pi.mul_apply, ← ENNReal.ofReal_mul (hf0 _), mul_comm] using h
  have hM : (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * f y)) ≤
      ENNReal.ofReal (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * f y)).toReal :=
    (ENNReal.ofReal_toReal hmoment.ne).symm.le
  intro p hp
  rcases lt_or_eq_of_le hp.1 with hsp | hsp
  · -- At strict times the prescribed continuity already applies on an open set.
    exact (hcont.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hsp, Set.mem_univ _⟩)).continuousWithinAt
  · -- At the initial time combine the uniform density error with continuity of f.
    rcases p with ⟨t, x⟩
    dsimp only at hsp
    subst t
    apply Metric.continuousWithinAt_iff.2
    intro ε hε
    obtain ⟨r, hr, hfr⟩ := Metric.continuousAt_iff.1 f.continuous.continuousAt
      (ε / 2) (half_pos hε)
    obtain ⟨R, η, δ, hη, hδ, hδlim⟩ :=
      hlim (|β| + 1) (|x| + 1) (|s| + 1)
        (by positivity) (by positivity) (by positivity)
        f f.continuous hf0 hmoment
        (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * f y)).toReal
        (ε / 2) (half_pos hε)
    have hclose : ∀ y ∈ Set.Icc (-R) R, |f y - f y| < η := by
      intro y _
      simpa only [sub_self, abs_zero] using hη
    have hlocal := hδlim f f.continuous hf0 hclose hM
    refine ⟨min r (min δ 1), lt_min hr (lt_min hδ zero_lt_one), ?_⟩
    intro q hq hqdist
    have hdist := (max_lt_iff.1 (show max (dist q.1 s) (dist q.2 x) <
        min r (min δ 1) from hqdist))
    have hqr : dist q.2 x < r := hdist.2.trans_le (min_le_left _ _)
    have hqtδ : dist q.1 s < δ :=
      hdist.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hqt1 : dist q.1 s < 1 :=
      hdist.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hqx1 : dist q.2 x < 1 :=
      hdist.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hfx : |f q.2 - f x| < ε / 2 := hfr hqr
    rw [Real.dist_eq] at hqtδ hqt1 hqx1
    rw [Real.dist_eq, hVs]
    rcases lt_or_eq_of_le hq.1 with hsq | hsq
    · have hsbox : s ∈ Set.Icc (-(|s| + 1)) (|s| + 1) := by
        constructor <;> linarith [le_abs_self s, neg_abs_le s]
      have htbox : q.1 ∈ Set.Icc (-(|s| + 1)) (|s| + 1) := by
        have habs := abs_lt.1 hqt1
        constructor <;> linarith [le_abs_self s, neg_abs_le s]
      have hxbox : q.2 ∈ Set.Icc (-(|x| + 1)) (|x| + 1) := by
        have habs := abs_lt.1 hqx1
        constructor <;> linarith [le_abs_self x, neg_abs_le x]
      have hβbox : β ∈ Set.Icc (-(|β| + 1)) (|β| + 1) := by
        constructor <;> linarith [le_abs_self β, neg_abs_le β]
      have hgap : q.1 - s < δ := (le_abs_self _).trans_lt hqtδ
      have herror := (hlocal s q.1 q.2 β hsq hsbox htbox hgap hxbox hβbox).2.2.2
      rw [← hV q.1 hsq q.2] at herror
      calc |V q.1 q.2 - f x| ≤ |V q.1 q.2 - f q.2| + |f q.2 - f x| :=
            abs_sub_le _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add herror hfx
        _ = ε := add_halves ε
    · rw [← hsq, hVs]
      exact hfx.trans (half_lt_self hε)

end GreensCDRP

end
