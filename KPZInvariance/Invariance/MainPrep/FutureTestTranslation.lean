module

public import KPZInvariance.Noise.FutureIndependence
public import KPZInvariance.Frozen.BI.K18MainTheorem.TimeTranslateNoiseTest
public import Mathlib.MeasureTheory.Group.Prod

/-! Translation of future tests and their inner products, [BI-7.5]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Translation has the representative `h(r-u,z)` in [BI-7.5]. -/
theorem timeTranslateNoiseTest_coeFn (u : ℝ)
    (h : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    timeTranslateNoiseTest u h =ᵐ[volume]
        fun p : ℝ × ℝ => h (p.1 - u, p.2) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving h
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (-u, 0))] with p hp
  have heq : p + (-u, 0) = (p.1 - u, p.2) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_eq_add_neg]
  exact hp.trans (congrArg (fun q => h q) heq)

/-- Zero time translation fixes each test; [BI-7.5]. -/
theorem timeTranslateNoiseTest_zero (h : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    timeTranslateNoiseTest 0 h = h := by
  unfold timeTranslateNoiseTest
  have heq : (fun p : ℝ × ℝ => p + (-(0 : ℝ), 0)) = id := by
    funext p
    simp only [neg_zero, ← Prod.zero_eq_mk, add_zero, id_eq]
  simp only [heq]
  exact Lp.compMeasurePreserving_id_apply h

/-- Time translations compose by addition of their parameters; [BI-7.5]. -/
theorem timeTranslateNoiseTest_add (u v : ℝ)
    (h : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    timeTranslateNoiseTest u (timeTranslateNoiseTest v h) =
      timeTranslateNoiseTest (u + v) h := by
  unfold timeTranslateNoiseTest
  rw [← Lp.compMeasurePreserving_comp_apply]
  have heq : ((fun p : ℝ × ℝ => p + (-v, 0)) ∘
      (fun p : ℝ × ℝ => p + (-u, 0))) =
      (fun p : ℝ × ℝ => p + (-(u + v), 0)) := by
    funext p
    ext <;> simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add] <;> ring
  simp only [heq]

/-- Translation bijects the future support conditions at `t` and `t+u`;
[BI-7.5]. -/
theorem timeTranslateNoiseTest_mem_future_iff (t u : ℝ)
    (h : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    timeTranslateNoiseTest u h ∈
      GreensCDRP.timeBandL2 ((t + u : ℝ) : EReal) ⊤ (EReal.coe_lt_top (t + u)) ↔
    h ∈ GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t) := by
  -- Pull the support event back along the Lebesgue-preserving translation.
  have hf (a b : ℝ) (g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
      (hg : g ∈ GreensCDRP.timeBandL2 (a : EReal) ⊤ (EReal.coe_lt_top a)) :
      timeTranslateNoiseTest b g ∈
        GreensCDRP.timeBandL2 ((a + b : ℝ) : EReal) ⊤ (EReal.coe_lt_top (a + b)) := by
    filter_upwards [timeTranslateNoiseTest_coeFn b g,
      (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (-b, 0)).quasiMeasurePreserving.ae hg]
      with p hp hgp
    intro hout
    rw [hp]
    have heq : p + (-b, 0) = (p.1 - b, p.2) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_eq_add_neg]
    rw [heq] at hgp
    apply hgp
    simp only [Set.mem_Icc, EReal.coe_le_coe_iff, le_top, and_true,
      not_le] at hout ⊢
    linarith only [hout]
  constructor
  · intro hh
    have hinv := hf (t + u) (-u) _ hh
    rw [timeTranslateNoiseTest_add, neg_add_cancel, timeTranslateNoiseTest_zero] at hinv
    rw [show t + u + -u = t by ring] at hinv
    exact hinv
  · exact hf t u h

/-- The future-test translation preserves real inner products; [BI-7.5]. -/
theorem timeTranslateNoiseTest_inner (u : ℝ)
    (h k : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    inner ℝ (timeTranslateNoiseTest u h) (timeTranslateNoiseTest u k) =
      inner ℝ h k := by
  exact (Lp.compMeasurePreservingₗᵢ ℝ _
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (-u, 0))).inner_map_map h k

/-- Pulling white noise back by the test translation is isonormal, without
completeness of the probability space; [BI-7.5]. -/
theorem isIsonormalProcess_timeTranslateNoiseTest
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Setting P) (u : ℝ) :
    GaussianAnalysis.IsIsonormalProcess P
      (fun h => S.W (timeTranslateNoiseTest u h)) := by
  let A := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2)
    (fun p : ℝ × ℝ => p + (-u, 0))
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (-u, 0))
  have hW : GaussianAnalysis.IsIsonormalProcess P S.W := S.white_noise
  -- Finite Gaussian families and means pull back by the linear isometry.
  refine ⟨fun h => hW.1 (A h), hW.2.1.comp_right A, fun h => hW.2.2.1 (A h), ?_, ?_⟩
  · intro a b h k
    change ∀ᵐ ω ∂P, S.W (A (a • h + b • k)) ω = _
    rw [map_add, map_smul, map_smul]
    exact hW.2.2.2.1 a b (A h) (A k)
  · intro h k
    exact ⟨(hW.2.2.2.2 (A h) (A k)).1,
      (hW.2.2.2.2 (A h) (A k)).2.trans (timeTranslateNoiseTest_inner u h k)⟩

end KPZInvariance
