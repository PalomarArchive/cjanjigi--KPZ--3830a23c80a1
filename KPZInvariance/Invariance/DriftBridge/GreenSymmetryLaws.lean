module

public import KPZInvariance.Setting
public import GreensCDRP.Chaos.Law.Covariance
public import GreensCDRP.WalshChaos.RnFieldMeasurable

/-! Finite Green-field symmetry laws used in [BI-7.2] and [BI-7.5]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω)
variable (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
variable (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)

include hZ

/-- The Brownian input is independent of every finite Green vector in a
deterministic time band; [BI-7.2]. The band includes ambient null events. -/
theorem brownian_indep_green_fin_eval
    [IsProbabilityMeasure P] [P.IsComplete]
    (s t : ℝ) (hst : s < t) (n : ℕ) (y x : Fin n → ℝ) :
    IndepFun S.B
      (fun ω i => GreensCDRP.greenFunction (Z ω) 1 s (y i) t (x i) hst) P := by
  -- Restrict whole-noise independence only after adjoining the null sigma-algebra.
  have hband : GreensCDRP.noiseSigma P S.W s t (EReal.coe_lt_coe_iff.mpr hst) ≤
      MeasurableSpace.comap (fun ω h => S.W h ω) MeasurableSpace.pi ⊔
        GreensCDRP.nullSigmaAlgebra P := by
    unfold GreensCDRP.noiseSigma
    refine sup_le_sup (iSup₂_le fun f _ => ?_) le_rfl
    exact ((measurable_pi_apply f).comp
      (comap_measurable (fun ω h => S.W h ω))).comap_le
  have hcoord (i : Fin n) := GreensCDRP.measurable_noiseSigma_rnField_apply P S.W Z hZ
    s (y i) t (x i) 1 hst
  have hgreen : Measurable[GreensCDRP.noiseSigma P S.W s t
      (EReal.coe_lt_coe_iff.mpr hst)]
      (fun ω i => GreensCDRP.greenFunction (Z ω) 1 s (y i) t (x i) hst) := by
    let : MeasurableSpace Ω := GreensCDRP.noiseSigma P S.W s t
      (EReal.coe_lt_coe_iff.mpr hst)
    apply measurable_pi_iff.mpr
    intro i
    exact (hcoord i).const_mul _
  exact indep_of_indep_of_le_right
    (GreensCDRP.indep_sup_nullSigmaAlgebra_right P S.independent)
    (hgreen.comap_le.trans hband)

/-- Shearing about the initial time fixes the starting coordinates and gives
the exponential Green factor with the positive endpoint shift; [BI-7.2]. -/
theorem green_shear_fin_eval_identDistrib
    [IsProbabilityMeasure P] [P.IsComplete]
    (lam s t : ℝ) (hst : s < t) (n : ℕ) (y x : Fin n → ℝ) :
    IdentDistrib
      (fun ω i => GreensCDRP.greenFunction (Z ω) 1 s (y i) t (x i) hst)
      (fun ω i => Real.exp (lam * (x i - y i) + lam ^ 2 * (t - s) / 2) *
        GreensCDRP.greenFunction (Z ω) 1 s (y i) t (x i + lam * (t - s)) hst)
      P P := by
  -- Both finite families use the same multiple-integral witnesses from hZ.
  obtain ⟨hZm, I, hI, hchaos⟩ := hZ
  choose V hV he using fun i => (hchaos s (y i) t (x i) 1 hst.le).1 hst
  choose V' hV' he' using fun i =>
    (hchaos s (y i) t (x i + lam * (t - s)) 1 hst.le).1 hst
  have hlaw := (GreensCDRP.normalized_chaos_shear_joint_identDistrib
    P S.W I n (fun _ => s) y (fun _ => t) x (fun _ => 1) s lam V V'
    S.white_noise (fun k _ => hI k) (fun _ => hst) hV
    (by simpa only [sub_self, mul_zero, add_zero] using hV')).2.symm
  -- Pointwise chaos agreement is intersected over this finite family only.
  have hleft : IdentDistrib
      (fun ω i => GreensCDRP.greenFunction (Z ω) 1 s (y i) t (x i) hst)
      (fun ω i => GreensCDRP.heat (t - s) (x i - y i) * (1 + (V i : Ω → ℝ) ω)) P P := by
    apply IdentDistrib.of_ae_eq
      (measurable_pi_iff.mpr fun i =>
        ((ContinuousMap.measurable_eval _).comp hZm).const_mul _).aemeasurable
    filter_upwards [ae_all_iff.mpr he] with ω hω
    funext i
    exact congrArg (fun r => GreensCDRP.heat (t - s) (x i - y i) * r) (hω i)
  have hright : IdentDistrib
      (fun ω i => Real.exp (lam * (x i - y i) + lam ^ 2 * (t - s) / 2) *
        GreensCDRP.greenFunction (Z ω) 1 s (y i) t (x i + lam * (t - s)) hst)
      (fun ω i => Real.exp (lam * (x i - y i) + lam ^ 2 * (t - s) / 2) *
        (GreensCDRP.heat (t - s) ((x i + lam * (t - s)) - y i) *
          (1 + (V' i : Ω → ℝ) ω))) P P := by
    apply IdentDistrib.of_ae_eq
      (measurable_pi_iff.mpr fun i =>
        (((ContinuousMap.measurable_eval _).comp hZm).const_mul _).const_mul _).aemeasurable
    filter_upwards [ae_all_iff.mpr he'] with ω hω
    funext i
    exact congrArg (fun r => Real.exp (lam * (x i - y i) + lam ^ 2 * (t - s) / 2) *
      (GreensCDRP.heat (t - s) ((x i + lam * (t - s)) - y i) * r)) (hω i)
  simp only [sub_self, mul_zero, add_zero] at hlaw
  exact hleft.trans (hlaw.trans hright.symm)

/-- Translating both deterministic times preserves every finite Green law;
[BI-7.5], using the shift law cited from [BI-7.2]. -/
theorem green_timeTranslate_fin_eval_identDistrib
    [IsProbabilityMeasure P] [P.IsComplete]
    (s t u : ℝ) (hst : s < t) (n : ℕ) (y x : Fin n → ℝ) :
    IdentDistrib
      (fun ω i => GreensCDRP.greenFunction (Z ω) 1
        (s + u) (y i) (t + u) (x i) (by linarith only [hst]))
      (fun ω i => GreensCDRP.greenFunction (Z ω) 1 s (y i) t (x i) hst) P P := by
  have hstu : s + u < t + u := by linarith only [hst]
  -- Extract the original and translated sums from one common chaos family.
  obtain ⟨hZm, I, hI, hchaos⟩ := hZ
  choose V hV he using fun i => (hchaos s (y i) t (x i) 1 hst.le).1 hst
  choose V' hV' he' using fun i =>
    (hchaos (s + u) (y i) (t + u) (x i) 1 hstu.le).1 hstu
  have hlaw := (GreensCDRP.normalized_chaos_shift_joint_identDistrib
    P S.W I n (fun _ => s) y (fun _ => t) x (fun _ => 1) u 0 V V'
    S.white_noise (fun k _ => hI k) (fun _ => hst) hV
    (by simpa only [add_zero] using hV')).2
  have hleft : IdentDistrib
      (fun ω i => GreensCDRP.greenFunction (Z ω) 1 (s + u) (y i) (t + u) (x i) hstu)
      (fun ω i => GreensCDRP.heat ((t + u) - (s + u)) (x i - y i) *
        (1 + (V' i : Ω → ℝ) ω)) P P := by
    apply IdentDistrib.of_ae_eq
      (measurable_pi_iff.mpr fun i =>
        ((ContinuousMap.measurable_eval _).comp hZm).const_mul _).aemeasurable
    filter_upwards [ae_all_iff.mpr he'] with ω hω
    funext i
    exact congrArg (fun r => GreensCDRP.heat ((t + u) - (s + u)) (x i - y i) * r) (hω i)
  have hright : IdentDistrib
      (fun ω i => GreensCDRP.greenFunction (Z ω) 1 s (y i) t (x i) hst)
      (fun ω i => GreensCDRP.heat (t - s) (x i - y i) * (1 + (V i : Ω → ℝ) ω)) P P := by
    apply IdentDistrib.of_ae_eq
      (measurable_pi_iff.mpr fun i =>
        ((ContinuousMap.measurable_eval _).comp hZm).const_mul _).aemeasurable
    filter_upwards [ae_all_iff.mpr he] with ω hω
    funext i
    exact congrArg (fun r => GreensCDRP.heat (t - s) (x i - y i) * r) (hω i)
  simp only [add_zero] at hlaw
  exact hleft.trans (hlaw.trans hright.symm)

end KPZInvariance
