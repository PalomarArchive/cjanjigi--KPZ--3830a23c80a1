module

public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import GreensCDRP.Frozen.KMG.StrictTotalPositivity
public import Mathlib.Order.Fin.Tuple

/-! The same-time CDRP Green-function crossing inequality from strict total positivity. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- CDRP point-source ratios strictly increase with the source coordinate on one
measurable probability-one event (manuscript `lm:comp`, equation `crossing`). -/
theorem green_crossing_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧ ∀ ω ∈ E,
      ∀ x y : ℝ, x < y → ∀ s t : ℝ, s < t → ∀ v w : ℝ, v < w →
        ∃ qv qw : ℝ,
          is_point_source_ratio (Z ω) s v t x t y qv ∧
          is_point_source_ratio (Z ω) s w t x t y qw ∧ qv < qw := by
  -- Choose a measurable subset of the common total-positivity event first.
  have hae := GreensCDRP.greenFunction_strict_total_positivity_ae Ω P W hW Z hZ
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  refine ⟨Nᶜ, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hN, ?_⟩
  intro ω hω
  have hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z ω) := by
    by_contra hn
    exact hω (hNsub hn)
  intro x y hxy s t hst v w hvw
  -- Rank one gives positivity of the physical kernels at temperature one.
  have hp : ∀ u : ℝ, 0 < AppendixC.green (Z ω) s u t x hst := by
    intro u
    have h := hz 1 (by decide) s t hst 1 (fun _ => x) (fun _ => u)
      (by intro i j hij; have : i = j := Subsingleton.elim _ _
          exact (ne_of_lt hij this).elim)
      (by intro i j hij; have : i = j := Subsingleton.elim _ _
          exact (ne_of_lt hij this).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green (Z ω) s u t x hst)) at h
    rw [Matrix.det_fin_one] at h
    exact h
  -- Rank two uses increasing sources and endpoints, in that order in the matrix.
  have hm := hz 2 (by decide) s t hst 1 ![x, y] ![v, w]
    (strictMono_vecEmpty.vecCons hxy) (strictMono_vecEmpty.vecCons hvw)
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) =>
    AppendixC.green (Z ω) s (![v, w] i) t (![x, y] j) hst)) at hm
  rw [Matrix.det_fin_two] at hm
  -- The guarded quotients witness the two ratios; divide by positive denominators.
  refine ⟨AppendixC.green (Z ω) s v t y hst / AppendixC.green (Z ω) s v t x hst,
    AppendixC.green (Z ω) s w t y hst / AppendixC.green (Z ω) s w t x hst,
    ⟨hst, hst, hp v, rfl⟩, ⟨hst, hst, hp w, rfl⟩, ?_⟩
  apply (div_lt_div_iff₀ (hp v) (hp w)).mpr
  exact (sub_pos.mp hm).trans_eq (mul_comm _ _)

end KPZErgodicity

end
