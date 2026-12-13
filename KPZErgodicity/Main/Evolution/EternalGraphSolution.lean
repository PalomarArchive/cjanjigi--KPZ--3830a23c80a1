module

public import KPZErgodicity.Main.Evolution.EternalGraphPath
public import KPZErgodicity.Frozen.Main.EternalSolution.EternalSolution
import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionIntegralAe
import KPZErgodicity.State.NormalizedProfiles
import GreensCDRP.Frozen.InitialConditions.Semigroup
import GreensCDRP.Topology.CICM.Basic
import Mathlib

/-! The constructed invariant-graph path solves the eternal SHE (`lm:u-f`, KM-E7). -/

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory
open scoped ENNReal Topology

private theorem superposition_density
    (z : GreensCDRP.NormalizedGreenFunction) (s t x : ℝ) (hst : s < t) (f : Profile) :
    GreensCDRP.superposition z 1 s t x hst (density f) =
      ∫⁻ y, ENNReal.ofReal (f.1 y) * ENNReal.ofReal
        (GreensCDRP.heat (t - s) (x - y) * z (⟨(s, y, t, x), hst.le⟩, 1)) := by
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable volume
    f.2.1.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _

/-- `lm:u-f`, `f->u1`, `CK8`, and `u999` (KM-E7): the path constructed from an
invariant profile is an eternal physical SHE solution, has fixed-shift covariance
of its spatial classes, and recovers the invariant profile at time zero. -/
theorem exists_eternal_solution_of_invariant_graph
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D) (f : InvariantProfile D) :
    ∃ u : EternalSolution M B,
      ∀ᵐ ω ∂M.probability, f.1 ω = normalize ((u.1 ω).1 0) := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : PolishSpace State := normalized_profile_polish.1
  -- `f->u1`: keep the accepted measurable path and all its integer windows.
  obtain ⟨u, hum, hpath⟩ := exists_normalized_path_of_invariant_graph M B D hD f
  -- At each fixed real time, normalization cancels the window denominator.
  have htime (t : ℝ) : ∀ᵐ ω ∂M.probability,
      normalize ((u ω).1 t) = f.1 (B.theta t ω) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-(min t 0))
    have hnt : -(n : ℝ) < t := by
      have := min_le_left t 0
      linarith only [hn, this]
    filter_upwards [hpath, physical_solution_regular_ae M,
      sols_invariant_graph_restart_ae M B D hD f (-(n : ℝ)) t hnt]
      with ω hratio hregular hrestart
    obtain ⟨h, hrestart⟩ := hrestart
    have hd : 0 < (physicalSolution M (-(n : ℝ)) ⟨0, by simp⟩ ω
        (f.1 (B.theta (-(n : ℝ)) ω)).1 0).toReal :=
      ((hregular _ _).valid _).2.2.1 0
    apply Eq.trans (b := sols M (-(n : ℝ)) ⟨t, hnt.le⟩ ⟨ω, h⟩
      (f.1 (B.theta (-(n : ℝ)) ω))) _ hrestart
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change ((u ω).1 t).1 x / ((u ω).1 t).1 0 =
      (physicalSolution M (-(n : ℝ)) ⟨t, hnt.le⟩ ω
        (f.1 (B.theta (-(n : ℝ)) ω)).1 x).toReal /
      (physicalSolution M (-(n : ℝ)) ⟨t, hnt.le⟩ ω
        (f.1 (B.theta (-(n : ℝ)) ω)).1 0).toReal
    rw [hratio n t hnt.le x, hratio n t hnt.le 0]
    exact div_div_div_cancel_right₀ hd.ne' _ _
  -- `u999`: for a fixed shift, intersect only over rational terminal times.
  have hcov : has_eternal_shift_covariance B u := by
    intro r
    have hrat (q : ℚ) : ∀ᵐ ω ∂M.probability,
        normalize ((u (B.theta r ω)).1 (q : ℝ)) =
          normalize ((u ω).1 ((q : ℝ) + r)) := by
      filter_upwards [(B.measure_preserving r).quasiMeasurePreserving.ae (htime q),
        htime ((q : ℝ) + r)] with ω hshift hsum
      rw [hshift, hsum, B.theta_add]
    filter_upwards [ae_all_iff.mpr hrat] with ω hω
    intro t
    -- Both normalized paths are continuous into the Hausdorff normalized slice.
    exact Rat.denseRange_cast.induction_on t
      (isClosed_eq (normalized_profile_polish.2.comp (u (B.theta r ω)).1.continuous)
        (normalized_profile_polish.2.comp
          ((u ω).1.continuous.comp (continuous_id.add continuous_const)))) hω
  -- `CK8`: one event supplies all windows, regularity, real integrals, and composition.
  have heternal : ∀ᵐ ω ∂M.probability, is_eternal_path (M.green ω) (u ω) := by
    filter_upwards [hpath, physical_solution_regular_ae M, physical_solution_integral_ae_provider M,
      GreensCDRP.superposition_semigroup Ω M.probability M.noise M.whiteNoise
        M.green M.rnField] with ω hratio hregular hintegral hsemi
    intro s t hst x
    by_cases h : s < t
    · obtain ⟨n, hn⟩ := exists_nat_gt (-(min s 0))
      have hns : -(n : ℝ) < s := by
        have := min_le_left s 0
        linarith only [hn, this]
      have hnt : -(n : ℝ) < t := hns.trans h
      let g : State := f.1 (B.theta (-(n : ℝ)) ω)
      let d : ℝ := (physicalSolution M (-(n : ℝ)) ⟨0, by simp⟩ ω g.1 0).toReal
      have hd : 0 < d := ((hregular _ g.1).valid _).2.2.1 0
      have hu (v : ℝ) (hv : -(n : ℝ) ≤ v) (y : ℝ) :
          ((u ω).1 v).1 y =
            (physicalSolution M (-(n : ℝ)) ⟨v, hv⟩ ω g.1 y).toReal / d :=
        hratio n v hv y
      have hfinite (v : ℝ) (hv : -(n : ℝ) ≤ v) (y : ℝ) :
          physicalSolution M (-(n : ℝ)) ⟨v, hv⟩ ω g.1 y ≠ ∞ :=
        (((hregular _ g.1).valid ⟨v, hv⟩).1 y).2.ne
      -- The intermediate density is the raw evolved density weighted by 1/d.
      have hscaled (y : ℝ) : ENNReal.ofReal (((u ω).1 s).1 y) =
          GreensCDRP.superposition (M.green ω) 1 (-(n : ℝ)) s y hns (density g.1) *
            (ENNReal.ofReal d)⁻¹ := by
        rw [hu s hns.le y, ENNReal.ofReal_div_of_pos hd, div_eq_mul_inv,
          ENNReal.ofReal_toReal (hfinite s hns.le y), physicalSolution, dite_eq_left hns]
      have hevolve :
          GreensCDRP.superposition (M.green ω) 1 s t x h (density ((u ω).1 s)) =
            ENNReal.ofReal (((u ω).1 t).1 x) := by
        let : IsLocallyFiniteMeasure (density g.1) :=
          IsLocallyFiniteMeasure.withDensity_ofReal g.1.2.1
        have hs := (hsemi (density g.1) (-(n : ℝ)) 0 t x 1 s hns h).1
        rw [superposition_density]
        have hmul (a b : ℝ≥0∞) : a * (ENNReal.ofReal d)⁻¹ * b =
            (b * a) * (ENNReal.ofReal d)⁻¹ := by ac_rfl
        simp_rw [hscaled, hmul]
        rw [lintegral_mul_const' _ _
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hd)), ← hs]
        rw [hu t hnt.le x, ENNReal.ofReal_div_of_pos hd, div_eq_mul_inv,
          ENNReal.ofReal_toReal (hfinite t hnt.le x), physicalSolution, dite_eq_left hnt]
      refine ⟨?_, ?_⟩
      · simpa only [sheDensity, dite_eq_right h.ne, sheDensityMeasure, density] using hevolve
      · intro hstrict
        -- The common real-integral theorem supplies every strict-time guard.
        have hi := hintegral s ((u ω).1 s) t hstrict x
        have hvalue : ((u ω).1 t).1 x =
            (GreensCDRP.superposition (M.green ω) 1 s t x hstrict
              (density ((u ω).1 s))).toReal := by
          rw [hevolve, ENNReal.toReal_ofReal (((u ω).1 t).2.2.1 x).le]
        have hini : GreensCDRP.she_initial_data ((u ω).1 s).1 :=
          ⟨((u ω).1 s).2.1.measurable.aemeasurable, ((u ω).1 s).2.2.1,
            fun _ ha => GreensCDRP.integrable_cicm ((u ω).1 s) ha⟩
        simp only [physicalSolution, dite_eq_left hstrict] at hi
        exact ⟨hini, hi.2.1, hi.2.2.1, hi.1, ((u ω).1 t).2.2.1 x,
          hvalue, hvalue.trans hi.2.2.2⟩
    · have hts : s = t := le_antisymm hst (le_of_not_gt h)
      subst t
      -- At equal times the density evolution is the prescribed initial value.
      refine ⟨?_, fun hstrict => (lt_irrefl s hstrict).elim⟩
      rw [sheDensity, dite_eq_left (rfl : s = s)]
  -- Assemble the literal solution from this same path and identify its time zero.
  refine ⟨⟨u, hum, heternal, hcov⟩, ?_⟩
  filter_upwards [htime 0] with ω hω
  rw [B.theta_zero] at hω
  exact hω.symm

end KPZErgodicity

end
