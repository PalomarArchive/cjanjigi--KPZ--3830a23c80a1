module

public import KPZHorizon.Frozen.OCY.StripCoupling.StripLift
public import KPZHorizon.Frozen.OCY.StripCoupling.SignedSdRowInterval
public import GreensCDRP.Noise.SpaceTimeNoise
public import GaussianAnalysis.WhiteNoise.Defs
public import PathLaws.Brownian.TwoSided
public import PathLaws.Brownian.Existence.WindowModification
public import PathLaws.Brownian.Existence.ContinuousWindowGlue
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.MeasureTheory.Function.Floor

/-! # Brownian rows of one space-time white noise

The strip realization in H, `lem:Ywhitenoise`, with KH-E42.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped ENNReal Topology

namespace KPZHorizon.WhiteNoiseRows

/-- The unit strips have counting measure as their image under the floor map;
this is the measure identity behind H, Brdef. -/
theorem floor_measurePreserving :
    MeasurePreserving (Int.floor : ℝ → ℤ) volume Measure.count := by
  refine ⟨Int.measurable_floor, ext_of_measurableAtoms fun r => ?_⟩
  simp only [measurableAtom_of_measurableSingletonClass, Measure.map_apply Int.measurable_floor
    (measurableSet_singleton r), Int.preimage_floor_singleton, Measure.count_singleton]
  rw [Real.volume_Ico]
  norm_num

/-- Replacing the first coordinate by its integer part preserves the row
measure in H, Brderiv. -/
theorem strip_measurePreserving :
    MeasurePreserving (fun z : ℝ × ℝ => (⌊z.1⌋, z.2)) volume sdNoiseMeasure :=
  floor_measurePreserving.prod (MeasurePreserving.id volume)

/-- The strip lift is an L² isometry, as in H, lem:Ywhitenoise, KH-E42. -/
noncomputable def stripIsometry :
    Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ strip_measurePreserving

/-- The L² strip lift has the pointwise formula of H, Brderiv. -/
theorem stripIsometry_ae (f : Lp ℝ 2 sdNoiseMeasure) :
    (stripIsometry f : ℝ × ℝ → ℝ) =ᵐ[volume] stripLift (f : ℤ × ℝ → ℝ) :=
  Lp.coeFn_compMeasurePreserving f strip_measurePreserving

/-- Restricting one white noise along the strip isometry gives the row noise
used in H, lem:Ywhitenoise. -/
theorem strip_whiteNoise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W) :
    IsWhiteNoise sdNoiseMeasure P (fun f => W (stripIsometry f)) := by
  refine ⟨fun f => hW.1 _, hW.2.1.comp_right stripIsometry,
    fun f => hW.2.2.1 _, ?_, ?_⟩
  · intro a b f g
    change ∀ᵐ ω ∂P, W (stripIsometry (a • f + b • g)) ω =
      a * W (stripIsometry f) ω + b * W (stripIsometry g) ω
    rw [map_add, map_smul, map_smul]
    exact hW.2.2.2.1 a b _ _
  · intro f g
    exact ⟨(hW.2.2.2.2 _ _).1,
      (hW.2.2.2.2 _ _).2.trans (stripIsometry.inner_map_map f g)⟩

private theorem row_interval_inner (r s : ℤ) (a b c d : ℝ) :
    inner ℝ (sdRowInterval r a b) (sdRowInterval s c d) =
      if r = s then max 0 (min b d - max a c) else 0 := by
  rw [sdRowInterval, sdRowInterval,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _
      (by simp [sdNoiseMeasure, Measure.prod_prod])
      (by simp [sdNoiseMeasure, Measure.prod_prod])]
  simp only [sdNoiseMeasure, prod_inter_prod, Measure.real, Measure.prod_prod]
  by_cases h : r = s
  · subst s
    simp only [inter_self, Measure.count_singleton, one_mul, ite_true]
    rw [Ioc_inter_Ioc, Real.volume_Ioc, ENNReal.toReal_ofReal']
    exact max_comm _ _
  · have he : ({r} : Set ℤ) ∩ {s} = ∅ := by
      exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton.mpr h)
    simp only [he, measure_empty, zero_mul, ENNReal.toReal_zero, h, ite_false]

/-- The signed row indicators have the two-sided Brownian covariance within
one row and zero covariance across rows, as required by H, Brdef. -/
theorem signed_interval_inner (r s : ℤ) (u v : ℝ) :
    inner ℝ (signedSdRowInterval r u) (signedSdRowInterval s v) =
      if r = s then PathLaws.twoSidedBrownianCovariance u v else 0 := by
  simp only [signedSdRowInterval, inner_sub_left, inner_sub_right, row_interval_inner]
  by_cases h : r = s
  · simp only [h, ite_true, PathLaws.twoSidedBrownianCovariance]
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
      rcases le_total u v with huv | huv <;>
      simp [abs_of_nonneg, abs_of_nonpos, hu, hv, huv,
        sub_nonneg.mpr, sub_nonpos.mpr] <;> linarith
  · simp only [h, ite_false, sub_zero]

private theorem signed_sub_inner (r : ℤ) (u v : ℝ) :
    inner ℝ (signedSdRowInterval r u - signedSdRowInterval r v)
      (signedSdRowInterval r u - signedSdRowInterval r v) = |u - v| := by
  simp only [inner_sub_left, inner_sub_right, signed_interval_inner, ite_true,
    PathLaws.twoSidedBrownianCovariance, sub_self, abs_zero, abs_sub_comm v u]
  ring

private theorem raw_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ) (hV : IsWhiteNoise sdNoiseMeasure P V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℤ) (u v : ℝ),
      (∫⁻ ω, ENNReal.ofReal (dist (V (signedSdRowInterval r u) ω)
        (V (signedSdRowInterval r v) ω) ^ (4 : ℝ)) ∂P) ≤
          ENNReal.ofReal (C * dist u v ^ (2 : ℝ)) := by
  obtain ⟨C, hC, hmom⟩ := gaussianReal_abs_rpow_moment_le 4 (by norm_num)
  refine ⟨C, hC, fun r u v => ?_⟩
  let f := signedSdRowInterval r u - signedSdRowInterval r v
  have hlin : V f =ᵐ[P] fun ω => V (signedSdRowInterval r u) ω -
      V (signedSdRowInterval r v) ω := by
    change ∀ᵐ ω ∂P, V f ω = V (signedSdRowInterval r u) ω - V (signedSdRowInterval r v) ω
    simpa only [f, one_smul, neg_one_smul, ← sub_eq_add_neg, one_mul, neg_one_mul]
      using hV.2.2.2.1 1 (-1) (signedSdRowInterval r u) (signedSdRowInterval r v)
  have hg := hV.2.1.hasGaussianLaw_eval f
  have hv : Var[V f; P] = |u - v| := by
    rw [variance_eq_integral (hV.1 f).aemeasurable, (hV.2.2.1 f).2]
    simp only [sub_zero, sq]
    exact (hV.2.2.2.2 f f).2.trans (signed_sub_inner r u v)
  have hlaw : HasLaw (V f) (gaussianReal 0 ⟨|u - v|, abs_nonneg _⟩) P := by
    refine ⟨(hV.1 f).aemeasurable, ?_⟩
    rw [hg.map_eq_gaussianReal, (hV.2.2.1 f).2, hv]
    congr 1
    exact Real.toNNReal_of_nonneg (abs_nonneg _)
  simp only [Real.dist_eq]
  have heq : (fun ω => ENNReal.ofReal (|V (signedSdRowInterval r u) ω -
      V (signedSdRowInterval r v) ω| ^ (4 : ℝ))) =ᵐ[P]
      fun ω => ENNReal.ofReal (|V f ω| ^ (4 : ℝ)) := by
    filter_upwards [hlin] with ω hω
    rw [hω]
  rw [lintegral_congr_ae heq,
    hlaw.lintegral_comp (f := fun z : ℝ => ENNReal.ofReal (|z| ^ (4 : ℝ))) (by fun_prop)]
  rw [← ofReal_integral_eq_lintegral_ofReal (hmom 0 ⟨|u - v|, abs_nonneg _⟩).1
    (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg z) _)]
  apply ENNReal.ofReal_le_ofReal
  have hbound := (hmom 0 ⟨|u - v|, abs_nonneg _⟩).2
  simp only [show (4 : ℝ) / 2 = 2 by norm_num, abs_zero,
    Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0), add_zero] at hbound
  change (∫ z : ℝ, |z| ^ (4 : ℝ) ∂gaussianReal 0 ⟨|u - v|, abs_nonneg _⟩) ≤
    C * |u - v| ^ (2 : ℝ) at hbound
  exact hbound

private theorem continuous_modification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Ω → ℝ)
    (hX : ∀ u, Measurable (X u)) (C : ℝ) (hC : 0 < C)
    (hmom : ∀ u v, (∫⁻ ω, ENNReal.ofReal (dist (X u ω) (X v ω) ^ (4 : ℝ)) ∂P) ≤
      ENNReal.ofReal (C * dist u v ^ (2 : ℝ))) :
    ∃ B : Ω → C(ℝ, ℝ), Measurable B ∧ ∀ u, (fun ω => B ω u) =ᵐ[P] X u := by
  classical
  let I : Set ℝ := univ
  let X' : I → Ω → ℝ := fun u => X u.1
  have hwin (n : ℕ) : ∃ Y : Ω → C(↥{u : I | |(u : ℝ)| ≤ (n : ℝ) + 1}, ℝ),
      Measurable Y ∧ ∀ u, ∀ᵐ ω ∂P, Y ω u = X' u.1 ω := by
    apply PathLaws.exists_window_modification P I isClosed_univ ((n : ℝ) + 1)
      (by positivity) X' (fun u => hX u.1) C 4 2 hC.le (by norm_num) (by norm_num)
    exact fun u v => hmom u.1.1 v.1.1
  choose Y hY hmod using hwin
  obtain ⟨E, hEm, hEone, H, hH, hHmod⟩ :=
    PathLaws.exists_glued_window_modification P I isClosed_univ X' (fun u => hX u.1)
      Y hY hmod
  -- Extend the continuous version from the measurable full event.
  obtain ⟨H', hH', hext⟩ := (MeasurableEmbedding.subtype_coe hEm).exists_measurable_extend
    hH (fun _ : Ω => ⟨(0 : C(I, ℝ))⟩)
  let e : C(I, ℝ) → C(ℝ, ℝ) := fun f =>
    ⟨fun u => f ⟨u, mem_univ u⟩, f.continuous.comp (continuous_id.subtype_mk _)⟩
  have he : Measurable e := ContinuousMap.measurable_iff_eval.mpr fun u =>
    ContinuousMap.measurable_eval (X := I) (Y := ℝ) ⟨u, mem_univ u⟩
  have hEae : ∀ᵐ ω ∂P, ω ∈ E :=
    mem_ae_iff.mpr ((prob_compl_eq_zero_iff hEm).mpr hEone)
  refine ⟨fun ω => e (H' ω), he.comp hH', fun u => ?_⟩
  have hsub : ∀ᵐ ω ∂P.comap (Subtype.val : E → Ω), H' ω.1 ⟨u, mem_univ u⟩ = X u ω.1 := by
    filter_upwards [hHmod ⟨u, mem_univ u⟩] with ω hω
    exact (congrArg (fun f : C(I, ℝ) => f ⟨u, mem_univ u⟩) (congrFun hext ω)).trans hω
  have hr : ∀ᵐ ω ∂P.restrict E, H' ω ⟨u, mem_univ u⟩ = X u ω :=
    (ae_restrict_iff_subtype hEm).mpr hsub
  filter_upwards [hEae, (ae_restrict_iff' hEm).mp hr] with ω hω h
  exact h hω

private theorem signed_sub (r : ℤ) (a b : ℝ) (hab : a ≤ b) :
    signedSdRowInterval r b - signedSdRowInterval r a = sdRowInterval r a b := by
  apply Lp.ext
  have hrow (u v : ℝ) : (sdRowInterval r u v : ℤ × ℝ → ℝ) =ᵐ[sdNoiseMeasure]
      ({r} ×ˢ Ioc u v).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_sub (signedSdRowInterval r b) (signedSdRowInterval r a),
    Lp.coeFn_sub (sdRowInterval r 0 b) (sdRowInterval r b 0),
    Lp.coeFn_sub (sdRowInterval r 0 a) (sdRowInterval r a 0),
    hrow 0 b, hrow b 0, hrow 0 a, hrow a 0, hrow a b] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₁]
  change (sdRowInterval r 0 b - sdRowInterval r b 0) z -
    (sdRowInterval r 0 a - sdRowInterval r a 0) z = _
  rw [h₂, h₃, Pi.sub_apply, Pi.sub_apply, h₄, h₅, h₆, h₇, h₈]
  simp only [indicator_apply, mem_prod, mem_singleton_iff, mem_Ioc]
  by_cases hr : z.1 = r
  · simp only [hr, true_and]
    by_cases ha : a < z.2 <;> by_cases hb : b < z.2 <;> by_cases hzero : 0 < z.2 <;>
      simp only [← not_lt, ha, hb, hzero, not_true_eq_false, not_false_eq_true,
        true_and, false_and, ite_true, ite_false] <;> linarith
  · simp only [hr, false_and, ite_false, sub_zero]

/-- Signed indicators of one row noise admit independent measurable continuous
two-sided Brownian versions, with the increment identity in H, Brdef and Brderiv. -/
theorem exists_brownian_rows {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ) (hV : IsWhiteNoise sdNoiseMeasure P V) :
    ∃ B : ℤ → Ω → C(ℝ, ℝ),
      (∀ r, Measurable (B r)) ∧
      (∀ r, PathLaws.IsTwoSidedBrownianReal (B r) P) ∧ iIndepFun B P ∧
      (∀ (r : ℤ) (u : ℝ), (fun ω => B r ω u) =ᵐ[P] V (signedSdRowInterval r u)) ∧
      ∀ (r : ℤ) (a b : ℝ), a ≤ b →
        V (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a := by
  -- Gaussian fourth moments give continuous modifications on every bounded window.
  obtain ⟨C, hC, hmom⟩ := raw_fourth_moment P V hV
  choose B hBmeas hmod using fun r : ℤ => continuous_modification P
    (fun u => V (signedSdRowInterval r u)) (fun u => hV.1 (signedSdRowInterval r u))
      C hC (hmom r)
  have hraw : IsGaussianProcess (fun z : ℤ × ℝ => V (signedSdRowInterval z.1 z.2)) P :=
    hV.2.1.comp_right (fun z : ℤ × ℝ => signedSdRowInterval z.1 z.2)
  have hg : IsGaussianProcess (fun z : ℤ × ℝ => fun ω => B z.1 ω z.2) P :=
    hraw.congr (Y := fun z : ℤ × ℝ => fun ω => B z.1 ω z.2)
      (fun z => (hmod z.1 z.2).symm)
  have hmean (r : ℤ) (u : ℝ) :
      Integrable (fun ω => B r ω u) P ∧ (∫ ω, B r ω u ∂P) = 0 :=
    ⟨(hV.2.2.1 (signedSdRowInterval r u)).1.congr (hmod r u).symm,
      (integral_congr_ae (hmod r u)).trans (hV.2.2.1 (signedSdRowInterval r u)).2⟩
  have hcov (r s : ℤ) (u v : ℝ) :
      Integrable (fun ω => B r ω u * B s ω v) P ∧
      (∫ ω, B r ω u * B s ω v ∂P) =
        if r = s then PathLaws.twoSidedBrownianCovariance u v else 0 := by
    have he := (hmod r u).mul (hmod s v)
    have h := hV.2.2.2.2 (signedSdRowInterval r u) (signedSdRowInterval s v)
    exact ⟨h.1.congr he.symm,
      (integral_congr_ae he).trans (h.2.trans (signed_interval_inner r s u v))⟩
  -- The within-row covariance identifies the two-sided Brownian law.
  have hB (r : ℤ) : PathLaws.IsTwoSidedBrownianReal (B r) P := by
    apply PathLaws.isTwoSidedBrownianReal_iff_gaussian_provider.mpr
    refine ⟨hg.comp_right (fun u => (r, u)), hmean r, fun u v => ?_⟩
    simpa only [ite_true] using hcov r r u v
  -- Disjoint rows have zero covariance; joint Gaussianity gives process independence.
  have hg' : IsGaussianProcess (fun z : (r : ℤ) × ℝ => fun ω => B z.1 ω z.2) P :=
    hg.comp_right (fun z : (r : ℤ) × ℝ => (z.1, z.2))
  have hi : iIndepFun (fun r ω => fun u => B r ω u) P :=
    hg'.iIndepFun_of_covariance_eq_zero (X := fun r u ω => B r ω u)
    (fun r u => ((ContinuousMap.measurable_eval u).comp (hBmeas r)).aemeasurable)
    (fun r s hrs u v => by
      rw [covariance_eq_sub (hg.hasGaussianLaw_eval (r, u)).memLp_two
        (hg.hasGaussianLaw_eval (s, v)).memLp_two, (hmean r u).2, (hmean s v).2,
        zero_mul, sub_zero]
      change (∫ ω, B r ω u * B s ω v ∂P) = 0
      exact (hcov r s u v).2.trans (ite_eq_right hrs))
  have hindep : iIndepFun B P := by
    rw [iIndepFun_iff_iIndep] at hi ⊢
    apply iIndep_of_iIndep_of_le hi
    intro r
    simp only [ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    rfl
  refine ⟨B, hBmeas, hB, hindep, hmod, fun r a b hab => ?_⟩
  -- Subtracting the signed indicators gives each forward interval exactly.
  have hlin : V (signedSdRowInterval r b - signedSdRowInterval r a) =ᵐ[P]
      fun ω => V (signedSdRowInterval r b) ω - V (signedSdRowInterval r a) ω := by
    change ∀ᵐ ω ∂P, V (signedSdRowInterval r b - signedSdRowInterval r a) ω = _
    simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg, one_mul, neg_one_mul]
      using hV.2.2.2.1 1 (-1) (signedSdRowInterval r b) (signedSdRowInterval r a)
  rw [signed_sub r a b hab] at hlin
  exact hlin.trans ((hmod r b).sub (hmod r a)).symm

end KPZHorizon.WhiteNoiseRows

end
