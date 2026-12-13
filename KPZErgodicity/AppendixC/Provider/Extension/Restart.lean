module

public import KPZErgodicity.Frozen.AppendixC.Extension.RestrictST
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
public import KPZErgodicity.Frozen.AppendixC.Extension.JointS
import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionRegularAe
import GreensCDRP.InitialConditions.Provider.Semigroup
import Mathlib

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem superposition_density (z : C(↥GreensCDRP.timeOrderedQuadruples × ℝ, ℝ)) (s t x : ℝ) (hst : s < t) (f : Profile) :
    GreensCDRP.superposition z 1 s t x hst (density f) =
      ∫⁻ y, ENNReal.ofReal (f.1 y) * ENNReal.ofReal
        (GreensCDRP.heat (t - s) (x - y) * z (⟨(s, y, t, x), hst.le⟩, 1)) := by
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable volume
    f.2.1.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _

/-- `b400`: restart preserves the logarithmic cocycle, including evaluations at T. -/
theorem restart_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (S T : ℝ) (hST : S < T) :
    ∀ᵐ ω ∂M.probability, ∃ h : IsRegularSample M ω, ∀ f : State,
      (restrictST hST.le (jointS M S (⟨ω, h⟩, f))).2 =
        bS M T ⟨ω, h⟩ (sols M S ⟨T, hST.le⟩ ⟨ω, h⟩ f) := by
  let := M.isProbability
  -- Work on the common regularity and superposition-semigroup event.
  filter_upwards [physical_solution_regular_ae_provider M,
    GreensCDRP.Provider.superposition_semigroup Ω M.probability M.noise M.whiteNoise
      M.green M.rnField] with ω hω hsemi
  refine ⟨hω, ?_⟩
  intro f
  let g := solutionProfile M S ⟨T, hST.le⟩ ω f.1 ((hω S f.1).valid _)
  have hg (x : ℝ) : g.1 x = (physicalSolution M S ⟨T, hST.le⟩ ω f.1 x).toReal := rfl
  have hfin (x : ℝ) : physicalSolution M S ⟨T, hST.le⟩ ω f.1 x ≠ ∞ :=
    ((hω S f.1).valid ⟨T, hST.le⟩).1 x |>.2.ne
  have hden : 0 < g.1 0 := g.2.2.1 0
  -- The normalized restarted profile evolves by the same scalar at every point.
  have hevolve (t : Set.Ici T) (x : ℝ) :
      (physicalSolution M T t ω (normalize g).1 x).toReal =
        (physicalSolution M S ⟨t.1, hST.le.trans t.2⟩ ω f.1 x).toReal / g.1 0 := by
    by_cases ht : T < t.1
    · let : IsLocallyFiniteMeasure (density f.1) :=
        IsLocallyFiniteMeasure.withDensity_ofReal f.1.2.1
      have hs := (hsemi (density f.1) S 0 t.1 x 1 T hST ht).1
      have hd := superposition_density (M.green ω) T t.1 x ht (normalize g).1
      conv_lhs => rw [physicalSolution, dite_eq_left ht]
      rw [hd]
      have hn (y : ℝ) : ENNReal.ofReal ((normalize g).1.1 y) =
          ENNReal.ofReal (g.1 y) * (ENNReal.ofReal (g.1 0))⁻¹ := by
        change ENNReal.ofReal (g.1 y / g.1 0) = _
        rw [ENNReal.ofReal_div_of_pos hden, div_eq_mul_inv]
      have hmul (a b : ℝ≥0∞) :
          a * (ENNReal.ofReal (g.1 0))⁻¹ * b =
            (b * a) * (ENNReal.ofReal (g.1 0))⁻¹ := by ac_rfl
      simp_rw [hn, hmul]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hden))]
      have hraw (y : ℝ) : ENNReal.ofReal (g.1 y) =
          GreensCDRP.superposition (M.green ω) 1 S T y hST (density f.1) := by
        rw [hg, ENNReal.ofReal_toReal (hfin y)]
        exact dite_eq_left hST
      conv_lhs =>
        enter [1, 1, 2, y]
        rw [hraw]
      rw [← hs]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hden.le, ← div_eq_mul_inv]
      rw [physicalSolution, dite_eq_left (hST.trans ht)]
    · have htT : t.1 = T := le_antisymm (le_of_not_gt ht) t.2
      have heqt : t = ⟨T, le_rfl⟩ := Subtype.ext htT
      subst t
      simp only [physicalSolution, dite_eq_right (lt_irrefl T), dite_eq_left hST]
      rw [ENNReal.toReal_ofReal ((normalize g).1.2.2.1 x).le]
      change g.1 x / g.1 0 = _
      rw [hg, physicalSolution, dite_eq_left hST]
  -- The two logarithms contain the same normalization constant, which cancels.
  ext q
  change Real.log (physicalSolution M S ⟨q.1.2.2.1, hST.le.trans q.2.2⟩ ω f.1 q.1.2.2.2).toReal -
      Real.log (physicalSolution M S ⟨q.1.1, hST.le.trans q.2.1⟩ ω f.1 q.1.2.1).toReal =
    Real.log (physicalSolution M T ⟨q.1.2.2.1, q.2.2⟩ ω (normalize g).1 q.1.2.2.2).toReal -
      Real.log (physicalSolution M T ⟨q.1.1, q.2.1⟩ ω (normalize g).1 q.1.2.1).toReal
  rw [hevolve, hevolve]
  rw [Real.log_div, Real.log_div]
  · ring
  · exact (((hω S f.1).valid _).2.2.1 _).ne'
  · exact hden.ne'
  · exact (((hω S f.1).valid _).2.2.1 _).ne'
  · exact hden.ne'

end KPZErgodicity.AppendixCExtension

end
