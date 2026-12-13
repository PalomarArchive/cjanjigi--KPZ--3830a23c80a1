module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K18MainTheorem.TimeTranslateNoiseTest
public import KPZInvariance.Invariance.MainPrep.FutureTestTranslation
public import GaussianAnalysis.Law.Isonormal
public import Mathlib.Probability.Process.FiniteDimensionalLaws

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Translation bijects the future test carriers and preserves the reindexed future noise law; [BI-7.5]. -/
theorem futureNoise_timeTranslate_law_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (t u : ℝ) :
    ∃ e : ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) ≃
        ↥(GreensCDRP.timeBandL2 ((t + u : ℝ) : EReal) ⊤ (EReal.coe_lt_top (t + u))),
      (∀ h, (e h).1 = timeTranslateNoiseTest u h.1) ∧
      IdentDistrib (fun ω h => futureNoise S.W (t + u) ω (e h))
        (futureNoise S.W t) P P := by
  classical
  -- Opposite translations restrict to inverse maps on the future-test carriers.
  let e : ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) ≃
      ↥(GreensCDRP.timeBandL2 ((t + u : ℝ) : EReal) ⊤ (EReal.coe_lt_top (t + u))) :=
    { toFun := fun h => ⟨timeTranslateNoiseTest u h.1,
        (timeTranslateNoiseTest_mem_future_iff t u h.1).2 h.2⟩
      invFun := fun h => ⟨timeTranslateNoiseTest (-u) h.1,
        by
          have hh := (timeTranslateNoiseTest_mem_future_iff (t + u) (-u) h.1).2 h.2
          rw [show t + u + -u = t by ring] at hh
          exact hh⟩
      left_inv := fun h => Subtype.ext (by
        dsimp only
        rw [timeTranslateNoiseTest_add, neg_add_cancel, timeTranslateNoiseTest_zero])
      right_inv := fun h => Subtype.ext (by
        dsimp only
        rw [timeTranslateNoiseTest_add, add_neg_cancel, timeTranslateNoiseTest_zero]) }
  refine ⟨e, fun _ => rfl, ?_⟩
  have hXm : Measurable (fun ω h => futureNoise S.W (t + u) ω (e h)) :=
    measurable_pi_iff.mpr (fun h => S.white_noise.1 (e h).1)
  have hYm : Measurable (futureNoise S.W t) :=
    measurable_futureNoise S.W S.white_noise.1 t
  -- Compare finite Gaussian families, then use their cylinder laws.
  apply (identDistrib_iff_forall_finset_identDistrib hXm.aemeasurable hYm.aemeasurable).2
  intro I
  let q := Fintype.equivFin I
  have hfin := GaussianAnalysis.isIsonormalProcess_joint_identDistrib P P
    (fun h => S.W (timeTranslateNoiseTest u h)) S.W
    (isIsonormalProcess_timeTranslateNoiseTest P S u) S.white_noise
    (Fintype.card I) (fun j => (q.symm j).1.1)
  have hcomp := hfin.comp (measurable_pi_iff.mpr
    (fun i => measurable_pi_apply (q i)))
  change IdentDistrib
    (fun ω (i : I) => S.W (timeTranslateNoiseTest u i.1.1) ω)
    (fun ω (i : I) => S.W i.1.1 ω) P P
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hcomp

end KPZInvariance
