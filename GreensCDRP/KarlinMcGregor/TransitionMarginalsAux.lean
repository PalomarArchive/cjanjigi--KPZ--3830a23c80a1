module

public import GreensCDRP.Polymer.OneSidedConditioningAux
public import GreensCDRP.Frozen.KMG.KmgForwardKernel
public import GreensCDRP.Frozen.KMG.KmgBackwardKernel
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Three-time projection and normalization for `eq:m2mpoly` and `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

private theorem lintegral_boundary_factors
    (μ ζ : Measure ℝ) [SigmaFinite μ] [SigmaFinite ζ]
    (A B : ℝ → ℝ → ℝ≥0∞)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (c : ℝ≥0∞) (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ y, ∫⁻ x, ∫⁻ w, (A y w * B w x / c) * H w ∂volume ∂ζ ∂μ) =
      ∫⁻ w, ((∫⁻ y, A y w ∂μ) * (∫⁻ x, B w x ∂ζ) / c) * H w := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      (A p.1.1 p.2 * B p.2 p.1.2 / c) * H p.2) :=
    (((hA.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hB.comp (measurable_snd.prodMk measurable_fst.snd))).div_const c).mul
        (hH.comp measurable_snd)
  calc
    _ = ∫⁻ y, ∫⁻ w, ∫⁻ x, (A y w * B w x / c) * H w ∂ζ ∂volume ∂μ := by
      apply lintegral_congr
      intro y
      exact lintegral_lintegral_swap
        (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
    _ = ∫⁻ w, ∫⁻ y, ∫⁻ x, (A y w * B w x / c) * H w ∂ζ ∂μ :=
      lintegral_lintegral_swap
        ((hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
          measurable_fst.snd)).lintegral_prod_right').aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro w
      have hAy : Measurable (fun y => A y w) := hA.comp (measurable_id.prodMk measurable_const)
      have hBx : Measurable (fun x => B w x) := hB.comp (measurable_const.prodMk measurable_id)
      simp only [div_eq_mul_inv, mul_assoc]
      simp_rw [lintegral_const_mul _ (hBx.mul_const (c⁻¹ * H w)),
        lintegral_mul_const _ hBx, lintegral_mul_const _ hAy]

/-- Projecting the three-time law in `eq:m2mpoly` integrates the two boundary
coordinates, leaving the product of the initial and terminal superpositions.
This is the one-time density calculation used in `prop:KMG`. -/
theorem m2m_single_interior_lintegral
    (z : NormalizedGreenFunction) (β s r t : ℝ) (hsr : s < r) (hrt : r < t)
    (μ ζ : Measure ℝ) [SigmaFinite μ] [SigmaFinite ζ]
    (hPair : (μ, ζ) ∈ icmm 4) (Q : PathLaw s t)
    (hpos : ∀ y w, 0 ≤ greenFunction z β s y r w hsr)
    (hgrid : ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
      (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t),
      ∃ hdenPos hdenFinite hpartitionField hstep,
        Q.toMeasure.map (fun X i => X (τ i)) =
          m2mFiniteDimLaw z β s t (hsr.trans hrt) μ ζ hPair τ hτ hs ht
            hdenPos hdenFinite hpartitionField hstep)
    (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ X, H (X ⟨r, hsr.le, hrt.le⟩) ∂Q.toMeasure) =
      ∫⁻ w, (superposition z β s r w hsr μ *
        terminalSuperposition z β r t w hrt ζ /
        measureToMeasurePartitionFunction z β s t (hsr.trans hrt) μ ζ) * H w := by
  classical
  let τ : Fin 3 → ↥(Icc s t) :=
    ![⟨s, le_rfl, (hsr.trans hrt).le⟩, ⟨r, hsr.le, hrt.le⟩,
      ⟨t, (hsr.trans hrt).le, le_rfl⟩]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hsr
    · exact hrt
  let A : ℝ → ℝ → ℝ≥0∞ := fun y w => ENNReal.ofReal (greenFunction z β s y r w hsr)
  let B : ℝ → ℝ → ℝ≥0∞ := fun w x => ENNReal.ofReal (greenFunction z β r w t x hrt)
  let c := measureToMeasurePartitionFunction z β s t (hsr.trans hrt) μ ζ
  have hA : Measurable (Function.uncurry A) :=
    (measurable_segment_green z β s r hsr Prod.fst Prod.snd
      measurable_fst measurable_snd).ennreal_ofReal
  have hB : Measurable (Function.uncurry B) :=
    (measurable_segment_green z β r t hrt Prod.fst Prod.snd
      measurable_fst measurable_snd).ennreal_ofReal
  -- Read the endpoint-inclusive law on the grid (s,r,t).
  have hh := m2m_grid_lintegral_local z β s t (hsr.trans hrt) μ ζ hPair Q τ hτ
    rfl rfl (hgrid 1 τ hτ rfl rfl) (fun q => H (q 1))
    (hH.comp (measurable_pi_apply 1))
  have hraw : (∫⁻ X, H (X ⟨r, hsr.le, hrt.le⟩) ∂Q.toMeasure) =
      ∫⁻ y, ∫⁻ x, ∫⁻ w, (A y w * B w x / c) * H w ∂volume ∂ζ ∂μ := by
    simp only [Nat.reduceAdd, Fin.prod_univ_two] at hh
    change (∫⁻ X, H (X ⟨r, hsr.le, hrt.le⟩) ∂Q.toMeasure) =
      ∫⁻ y, ∫⁻ x, ∫⁻ w : Fin 1 → ℝ,
        (ENNReal.ofReal (greenFunction z β s y r (w 0) hsr *
          greenFunction z β r (w 0) t x hrt) / c) * H (w 0) ∂volume ∂ζ ∂μ at hh
    rw [hh]
    apply lintegral_congr
    intro y
    apply lintegral_congr
    intro x
    simp_rw [ENNReal.ofReal_mul (hpos y _)]
    exact (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp
      (by fun_prop : Measurable (fun w => (A y w * B w x / c) * H w))
  -- Tonelli places the observation coordinate outside both boundary integrals.
  rw [hraw]
  exact lintegral_boundary_factors μ ζ A B hA hB c H hH

/-- A nonnegative measurable real density of a probability has finite real
integral and unit mass, as required in the normalization step of `prop:KMG`. -/
theorem integrable_integral_eq_one_of_map_density {s t : ℝ} (Q : PathLaw s t)
    (r : ↥(Icc s t)) (k : ℝ → ℝ) (hk : Measurable k) (hkn : ∀ w, 0 ≤ k w)
    (hm : Q.toMeasure.map (fun X => X r) = volume.withDensity (ENNReal.ofReal ∘ k)) :
    Integrable k volume ∧ (∫ w, k w) = 1 := by
  -- Total mass of the projected path probability is one.
  have hmass : (∫⁻ w, ENNReal.ofReal (k w)) = 1 := by
    have hh := congrArg (fun ν : Measure ℝ => ν univ) hm
    simpa only [Measure.map_apply (ContinuousMap.measurable_eval r) MeasurableSet.univ,
      preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, Function.comp_apply] using hh.symm
  have hi : Integrable k volume :=
    (lintegral_ofReal_ne_top_iff_integrable hk.aestronglyMeasurable
      (ae_of_all _ hkn)).mp (hmass ▸ ENNReal.one_ne_top)
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hkn) hk.aestronglyMeasurable,
    hmass, ENNReal.toReal_one]

end GreensCDRP
