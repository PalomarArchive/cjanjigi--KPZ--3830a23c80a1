module

public import PathLaws.Extension.Provider.KolmogorovExtension
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import GreensCDRP.Continuity.Provider.KolmogorovChentsovIsotropic
import GreensCDRP.Continuity.Provider.KolmogorovChentsovVersion
import GreensCDRP.Continuity.KCRoundNest
import Mathlib.Tactic

/-!
# Interval realization by the paper's Kolmogorov–Chentsov theorem

The construction in `prop:polyexist(i)` applies `thm:KC` to the projective
coordinate process. A sixth increment moment lifts to the two-dimensional
unit time triangle with `α = 1`, then restricts to its edge.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

/-- `prop:polyexist(i)`, using `thm:KC`: consistent interval laws with sixth
increment moments bounded by the cubed time gap have a continuous realization
with exactly the same finite marginals. -/
theorem exists_interval_continuousPathLaw {s t : ℝ} (hst : s < t)
    (S : Type u) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (P : ∀ F : Finset ↥(Icc s t), Measure (F → S))
    [∀ F, IsProbabilityMeasure (P F)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ↥(Icc s t) => S) P)
    (A : ℝ) (hA : 0 ≤ A)
    (hmom : ∀ u v : ↥(Icc s t),
      (∫⁻ z, ENNReal.ofReal (dist (z ⟨u, by simp⟩) (z ⟨v, by simp⟩) ^ (6 : ℝ))
        ∂(P ({u, v} : Finset ↥(Icc s t)))) ≤
        ENNReal.ofReal (A * dist u v ^ (3 : ℝ))) :
    ∃ Q : ProbabilityMeasure C(↥(Icc s t), S),
      ∀ F : Finset ↥(Icc s t),
        Q.toMeasure.map (fun f (u : F) => f u) = P F := by
  classical
  -- Extend the projective probabilities to the raw coordinate process.
  obtain ⟨μ, ⟨hμprob, hμ⟩, _⟩ :=
    PathLaws.existsUnique_projective_limit_probability_measure_provider ↥(Icc s t) (fun _ => S) P hP
  let : IsProbabilityMeasure μ := hμprob
  let X : ↥(Icc s t) → (↥(Icc s t) → S) → S := fun u ω => ω u
  have hX : ∀ u, Measurable (X u) := fun u => measurable_pi_apply u
  have hraw (u v : ↥(Icc s t)) :
      (∫⁻ ω, ENNReal.ofReal (dist (X u ω) (X v ω) ^ (6 : ℝ)) ∂μ) ≤
        ENNReal.ofReal (A * dist u v ^ (3 : ℝ)) := by
    have hm := hmom u v
    rw [← hμ ({u, v} : Finset ↥(Icc s t)),
      lintegral_map (by fun_prop) (Finset.measurable_restrict _)] at hm
    exact hm
  -- Rescale the interval and lift using the last coordinate of the unit triangle.
  let L := t - s
  have hL : 0 < L := sub_pos.mpr hst
  let e : ↥(kolmogorovChentsovIndexSet 0 0) → ↥(Icc s t) := fun r =>
    ⟨s + L * r.1 1, by
      have hr := mem_Icc_of_mem_kcIndexSet r.2 (1 : Fin 2)
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg hL.le hr.1)
      · have hh := mul_le_mul_of_nonneg_left hr.2 hL.le
        dsimp [L] at hh ⊢
        linarith⟩
  let F : ↥(kolmogorovChentsovIndexSet 0 0) → (↥(Icc s t) → S) → S := fun r => X (e r)
  have hFm : ∀ r, Measurable (F r) := fun r => hX (e r)
  have hscaled (r q : ↥(kolmogorovChentsovIndexSet 0 0)) :
      dist (e r) (e q) = L * |r.1 1 - q.1 1| := by
    change |(s + L * r.1 1) - (s + L * q.1 1)| = _
    rw [show (s + L * r.1 1) - (s + L * q.1 1) = L * (r.1 1 - q.1 1) by ring,
      abs_mul, abs_of_pos hL]
  have hinc (r q : ↥(kolmogorovChentsovIndexSet 0 0)) :
      (∫⁻ ω, ENNReal.ofReal (dist (F q ω) (F r ω) ^ (6 : ℝ)) ∂μ) ≤
        ENNReal.ofReal ((A * L ^ (3 : ℝ)) *
          ∑ i : Fin 2, |q.1 i - r.1 i| ^ (3 : ℝ)) := by
    refine (hraw (e q) (e r)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hscaled, Real.mul_rpow hL.le (abs_nonneg _), Fin.sum_univ_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg hA (Real.rpow_nonneg hL.le _))
  -- Apply thm:KC(a) with dimension two, α = 1 and ν = 6.
  let D : ↥(kolmogorovChentsovDyadicSet 0 0) → (↥(Icc s t) → S) → S := fun r =>
    F ⟨r.1, kcDyadicSet_subset_kcIndexSet 0 0 r.2⟩
  obtain ⟨Y, hYc, hYm, hYd, _⟩ :=
    Provider.kolmogorov_chentsov_isotropic 0 0 ⟨le_rfl, one_pos⟩ S _ μ D
      (fun r => hFm _) (A * L ^ (3 : ℝ)) 1 6
      (mul_nonneg hA (Real.rpow_nonneg hL.le _)) one_pos (by norm_num)
      (fun r q => by
        simpa only [D, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num]
          using hinc ⟨r.1, kcDyadicSet_subset_kcIndexSet 0 0 r.2⟩
            ⟨q.1, kcDyadicSet_subset_kcIndexSet 0 0 q.2⟩)
  -- Part (b) identifies the modification at every fixed triangle point.
  have hYF : ∀ r, ∀ᵐ ω ∂μ, Y r ω = F r ω :=
    (Provider.kolmogorov_chentsov_isModification_of_ae_eq_on_dyadics 0 0 ⟨le_rfl, one_pos⟩ S _ μ F hFm
      (A * L ^ (3 : ℝ)) (fun _ => 1) 6
      (mul_nonneg hA (Real.rpow_nonneg hL.le _)) (fun _ => one_pos) (by norm_num)
      (fun r q => by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num]
          using hinc r q) Y hYc hYm hYd).1
  -- Restrict to the edge (0, (u-s)/(t-s)), which recovers each original time.
  let R : ↥(Icc s t) → ↥(kolmogorovChentsovIndexSet 0 0) := fun u =>
    ⟨![0, (u.1 - s) / L], by
      have hu₀ : 0 ≤ (u.1 - s) / L := div_nonneg (sub_nonneg.mpr u.2.1) hL.le
      have hu₁ : (u.1 - s) / L ≤ 1 :=
        (div_le_one hL).mpr (by dsimp [L]; linarith only [u.2.2])
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 + 0 ∧
        0 + 0 ≤ (u.1 - s) / L ∧ (u.1 - s) / L ≤ 1
      simpa only [add_zero] using
        (show 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 ∧
            0 ≤ (u.1 - s) / L ∧ (u.1 - s) / L ≤ 1 from
          ⟨le_rfl, le_rfl, hu₀, hu₁⟩)⟩
  have hR : Continuous R := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact (continuous_subtype_val.sub continuous_const).div_const L
  have heR (u) : e (R u) = u := by
    apply Subtype.ext
    change s + L * ((u.1 - s) / L) = u.1
    rw [mul_comm L, div_mul_cancel₀ _ hL.ne']
    ring
  let H : (↥(Icc s t) → S) → C(↥(Icc s t), S) := fun ω =>
    ⟨fun u => Y (R u) ω, (hYc ω).comp hR⟩
  have hH : Measurable H :=
    ContinuousMap.measurable_iff_eval.mpr (fun u => hYm (R u))
  have hHX (u) : ∀ᵐ ω ∂μ, H ω u = X u ω := by
    simpa only [H, ContinuousMap.coe_mk, F, heR] using hYF (R u)
  -- Finite intersections of the modification equalities transfer all marginals.
  refine ⟨⟨μ.map H, inferInstance⟩, fun G => ?_⟩
  have heval : Measurable (fun f : C(↥(Icc s t), S) => fun u : G => f u) :=
    .of_eval fun u => ContinuousMap.measurable_eval u.1
  change (μ.map H).map _ = _
  rw [Measure.map_map heval hH]
  have hae : (fun ω => fun u : G => H ω u) =ᵐ[μ] G.restrict := by
    have hall := ae_all_iff.mpr (fun u : G => hHX u.1)
    filter_upwards [hall] with ω hω
    exact funext hω
  change μ.map (fun ω => fun u : G => H ω u) = P G
  rw [Measure.map_congr hae]
  exact hμ G

end GreensCDRP

end
