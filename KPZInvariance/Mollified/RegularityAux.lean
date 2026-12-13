module

public import KPZInvariance.Mollified.Regularity.Calculus
public import KPZInvariance.Mollified.Regularity.InitialKernelFTC
public import KPZInvariance.Mollified.Regularity.MollifiedMoments

/-! Compact envelopes and the spatial C¹ logarithmic weight in [BI-5.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable local instance : MeasurableSpace (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) := borel _
local instance : BorelSpace (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) := ⟨rfl⟩

/-- Finite spatial averaging preserves finite absolute moments; the compact
interval moment step of [BI-5.2]. -/
theorem finite_abs_integral_memLp {A Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] (ρ : Measure A) [IsFiniteMeasure ρ]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : A × Ω → ℝ) (mF : Measurable F)
    (q : ℝ) (hq : 1 ≤ q) (hF : MemLp F (ENNReal.ofReal q) (ρ.prod P)) :
    (∀ᵐ ω ∂P, Integrable (fun a => |F (a, ω)|) ρ) ∧
      MemLp (fun ω => ∫ a, |F (a, ω)| ∂ρ) (ENNReal.ofReal q) P := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hn : MemLp (fun z => |F z|) (ENNReal.ofReal q) (ρ.prod P) := by
    simpa only [Real.norm_eq_abs] using hF.norm
  have hi := hn.integrable (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q)
  have hp : Integrable (fun z => |F z| ^ q) (ρ.prod P) := by
    simpa only [Real.norm_eq_abs, abs_abs, ENNReal.toReal_ofReal hq0.le] using
      hn.integrable_norm_rpow (ne_of_gt (ENNReal.ofReal_pos.mpr hq0)) ENNReal.ofReal_ne_top
  exact (finite_path_average_memLp ρ P (fun z => |F z|) mF.norm
    (fun _ _ => abs_nonneg _) hi q hq hp)

/-- Finite spatial averaging preserves an L² bound for an absolute
insertion; Jensen's compact-interval step in [BI-5.2]. -/
theorem finite_abs_integral_memLp_two {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ρ : Measure A) [IsFiniteMeasure ρ] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : A × Ω → ℝ) (mF : Measurable F) (hF : MemLp F 2 (ρ.prod P)) :
    (∀ᵐ ω ∂P, Integrable (fun a => |F (a, ω)|) ρ) ∧
    MemLp (fun ω => ∫ a, |F (a, ω)| ∂ρ) 2 P := by
  simpa only [ENNReal.ofReal_ofNat] using
    finite_abs_integral_memLp ρ P F mF 2 (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hF)

/-- Compact supremum envelopes for a positive C¹ weight and its
logarithmic derivative, with the L² bounds used in [BI-5.2]. -/
theorem c1_weight_envelopes {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (L D H : ℝ × Θ → ℝ) (mL : Measurable L) (mD : Measurable D) (mH : Measurable H)
    (hL : ∀ x θ, 0 < L (x, θ))
    (hd : ∀ θ x, HasDerivAt (fun y => L (y, θ)) (L (x, θ) * D (x, θ)) x)
    (hcD : ∀ θ, Continuous (fun x => D (x, θ)))
    (hprim : ∀ᵐ θ ∂μ, ∀ x, IntervalIntegrable (fun y => H (y, θ)) volume 0 x ∧
      D (x, θ) = D (0, θ) + ∫ y in 0..x, H (y, θ))
    (hL₀ : MemLp (fun θ => L (0, θ)) 2 μ)
    (hD₀ : MemLp (fun θ => D (0, θ)) 2 μ)
    (hloc : ∀ n : ℕ, MemLp L 4 ((volume.restrict (Icc (-(n : ℝ)) n)).prod μ) ∧
      MemLp D 4 ((volume.restrict (Icc (-(n : ℝ)) n)).prod μ) ∧
      MemLp H 2 ((volume.restrict (Icc (-(n : ℝ)) n)).prod μ)) :
    ∃ E B : ℕ → Θ → ℝ, (∀ n, Integrable (E n) μ ∧ Integrable (fun θ => E n θ * B n θ) μ) ∧
      ∀ n : ℕ, ∀ᵐ θ ∂μ, ∀ x ∈ Icc (-(n : ℝ)) n,
        |L (x, θ)| ≤ E n θ ∧ |D (x, θ)| ≤ B n θ := by
  let E := fun (n : ℕ) θ => L (0, θ) + ∫ x in Icc (-(n : ℝ)) n, |L (x, θ) * D (x, θ)|
  let B := fun (n : ℕ) θ => |D (0, θ)| + ∫ x in Icc (-(n : ℝ)) n, |H (x, θ)|
  refine ⟨E, B, ?_, ?_⟩
  · intro n
    let ρ := (volume : Measure ℝ).restrict (Icc (-(n : ℝ)) n)
    have : IsFiniteMeasure ρ := ⟨by simpa only [ρ, Measure.restrict_apply_univ] using
      (isCompact_Icc (a := -(n : ℝ)) (b := n)).measure_lt_top⟩
    have : ENNReal.HolderTriple 4 4 2 := ENNReal.HolderTriple.of_toReal (by
      constructor <;> norm_num)
    have hLD : MemLp (fun z => L z * D z) 2 (ρ.prod μ) :=
      (hloc n).1.mul (hloc n).2.1
    have hE : MemLp (E n) 2 μ := hL₀.add
      (finite_abs_integral_memLp_two ρ μ _ (mL.mul mD) hLD).2
    have hDnorm : MemLp (fun θ => |D (0, θ)|) 2 μ := by
      simpa only [Real.norm_eq_abs] using hD₀.norm
    have hB : MemLp (B n) 2 μ := hDnorm.add
      (finite_abs_integral_memLp_two ρ μ _ mH (hloc n).2.2).2
    exact ⟨hE.integrable (by norm_num), hE.integrable_mul hB⟩
  · intro n
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-(n : ℝ)) n)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        (isCompact_Icc (a := -(n : ℝ)) (b := n)).measure_lt_top⟩
    have hiH := ((hloc n).2.2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).prod_left_ae
    filter_upwards [hprim, hiH] with θ hp hi
    intro x hx
    have hcLD : Continuous (fun y => L (y, θ) * D (y, θ)) :=
      (continuous_iff_continuousAt.mpr fun y => (hd θ y).continuousAt).mul (hcD θ)
    have hpL (x : ℝ) : L (x, θ) = L (0, θ) + ∫ y in 0..x, L (y, θ) * D (y, θ) := by
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd θ y)
        (hcLD.intervalIntegrable 0 x)
      linarith only [hh]
    exact ⟨by simpa only [E, abs_of_pos (hL 0 θ)] using
      primitive_abs_bound (Nat.cast_nonneg n) hcLD.integrableOn_Icc (fun y _ => hpL y) hx,
      primitive_abs_bound (Nat.cast_nonneg n) hi (fun y _ => (hp y).2) hx⟩

/-- Integrable compact envelopes justify a positive C¹ Wiener average
and differentiation under that average, as in [BI-5.2]. -/
theorem dominated_positive_path_average {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (P : Measure Ω) [IsProbabilityMeasure P]
    (L D : ℝ × (A × Ω) → ℝ) (mL : Measurable L) (mD : Measurable D)
    (hL : ∀ x θ, 0 < L (x, θ))
    (hd : ∀ θ x, HasDerivAt (fun y => L (y, θ)) (L (x, θ) * D (x, θ)) x)
    (hcD : ∀ θ, Continuous (fun x => D (x, θ)))
    (E B : ℕ → A × Ω → ℝ)
    (hi : ∀ n, Integrable (E n) (ρ.prod P) ∧ Integrable (fun θ => E n θ * B n θ) (ρ.prod P))
    (hb : ∀ n : ℕ, ∀ᵐ θ ∂ρ.prod P, ∀ x ∈ Icc (-(n : ℝ)) n,
      |L (x, θ)| ≤ E n θ ∧ |D (x, θ)| ≤ B n θ) :
    ∀ᵐ ω ∂P,
      (∀ x, Integrable (fun a => L (x, (a, ω))) ρ ∧
        Integrable (fun a => L (x, (a, ω)) * D (x, (a, ω))) ρ ∧
        0 < ∫ a, L (x, (a, ω)) ∂ρ) ∧
      ContDiff ℝ 1 (fun x => ∫ a, L (x, (a, ω)) ∂ρ) ∧
      ∀ x, HasDerivAt (fun y => ∫ a, L (y, (a, ω)) ∂ρ)
        (∫ a, L (x, (a, ω)) * D (x, (a, ω)) ∂ρ) x := by
  have he (n : ℕ) : ∀ᵐ ω ∂P, Integrable (fun a => E n (a, ω)) ρ ∧
      Integrable (fun a => E n (a, ω) * B n (a, ω)) ρ ∧
      ∀ᵐ a ∂ρ, ∀ x ∈ Icc (-(n : ℝ)) n,
        |L (x, (a, ω))| ≤ E n (a, ω) ∧ |D (x, (a, ω))| ≤ B n (a, ω) := by
    have hs := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := P) (ν := ρ)).quasiMeasurePreserving.ae (hb n))
    exact (hi n).1.prod_left_ae.and ((hi n).2.prod_left_ae.and hs)
  filter_upwards [ae_all_iff.mpr he] with ω hω
  have hpoint (x : ℝ) : Integrable (fun a => L (x, (a, ω))) ρ ∧
      Integrable (fun a => L (x, (a, ω)) * D (x, (a, ω))) ρ ∧
      HasDerivAt (fun y => ∫ a, L (y, (a, ω)) ∂ρ)
        (∫ a, L (x, (a, ω)) * D (x, (a, ω)) ∂ρ) x ∧
      ContinuousAt (fun y => ∫ a, L (y, (a, ω)) * D (y, (a, ω)) ∂ρ) x := by
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hx : x ∈ Ioo (-(n : ℝ)) n := abs_lt.mp hn
    have hs : Ioo (-(n : ℝ)) n ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have ml (y : ℝ) : Measurable (fun a => L (y, (a, ω))) :=
      mL.comp (f := fun a => (y, (a, ω))) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have md (y : ℝ) : Measurable (fun a => D (y, (a, ω))) :=
      mD.comp (f := fun a => (y, (a, ω))) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hbound : ∀ᵐ a ∂ρ, ∀ y ∈ Ioo (-(n : ℝ)) n,
        ‖L (y, (a, ω)) * D (y, (a, ω))‖ ≤ E n (a, ω) * B n (a, ω) := by
      filter_upwards [(hω n).2.2] with a ha
      intro y hy
      have hh := ha y ⟨hy.1.le, hy.2.le⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hh.1 hh.2 (abs_nonneg _) ((abs_nonneg _).trans hh.1)
    have hix : Integrable (fun a => L (x, (a, ω))) ρ :=
      (hω n).1.mono' (ml x).aestronglyMeasurable ((hω n).2.2.mono fun a ha => by
        simpa only [Real.norm_eq_abs] using (ha x ⟨hx.1.le, hx.2.le⟩).1)
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Filter.Eventually.of_forall fun y => (ml y).aestronglyMeasurable) hix
      ((ml x).mul (md x)).aestronglyMeasurable hbound (hω n).2.1
      (Filter.Eventually.of_forall fun a y _ => hd (a, ω) y)
    refine ⟨hix, hdiff.1, hdiff.2, ?_⟩
    apply continuousAt_of_dominated (Filter.Eventually.of_forall fun y => ((ml y).mul (md y)).aestronglyMeasurable)
      (Filter.mem_of_superset hs fun y hy => hbound.mono fun a ha => ha y hy) (hω n).2.1
    exact Filter.Eventually.of_forall fun a =>
      ((hd (a, ω) x).continuousAt.mul (hcD (a, ω)).continuousAt)
  refine ⟨fun x => ⟨(hpoint x).1, (hpoint x).2.1, ?_⟩, ?_, fun x => (hpoint x).2.2.1⟩
  · apply (integral_pos_iff_support_of_nonneg (fun a => (hL x (a, ω)).le) (hpoint x).1).mpr
    have heq : Function.support (fun a => L (x, (a, ω))) = univ := by
      ext a
      exact iff_of_true (hL x (a, ω)).ne' (mem_univ a)
    rw [heq, measure_univ]
    exact zero_lt_one
  · apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hpoint x).2.2.1.differentiableAt, ?_⟩
    have heq : deriv (fun x => ∫ a, L (x, (a, ω)) ∂ρ) =
        fun x => ∫ a, L (x, (a, ω)) * D (x, (a, ω)) ∂ρ :=
      funext fun x => (hpoint x).2.2.1.deriv
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun x => (hpoint x).2.2.2

/-- The logarithmic path weight has a measurable C¹ version with compact
Gaussian moments of both spatial derivatives; [BI-5.2]. -/
theorem mollified_logWeight_c1_all_moments {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) :
    ∃ A D : C(ℝ≥0, ℝ) × Ω → C(ℝ, ℝ), ∃ H : ℝ × (C(ℝ≥0, ℝ) × Ω) → ℝ,
      Measurable A ∧ Measurable D ∧ Measurable H ∧
      (∀ θ, ContDiff ℝ 1 (A θ)) ∧ (∀ θ x, HasDerivAt (A θ : ℝ → ℝ) (D θ x) x) ∧
      (∀ᵐ θ ∂ν.1.toMeasure.prod P, ∀ x, IntervalIntegrable (fun y => H (y, θ)) volume 0 x ∧
        D θ x = D θ 0 + ∫ y in 0..x, H (y, θ)) ∧
      (∀ x, ∀ᵐ θ ∂ν.1.toMeasure.prod P,
        A θ x = Real.log (pathWeight S b φ ε s T (PathLaws.brownianSegment T x θ.1) θ.2) ∧
        D θ x = GaussianAnalysis.basisSeriesRepresentative b S.W
          (pathKernelDerivative φ ε s T (PathLaws.brownianSegment T x θ.1)) θ.2 +
          mollifiedSlope φ ε (S.B θ.2) (x + θ.1 T)) ∧
      (∀ q : ℝ, 0 < q → MemLp (fun θ => D θ 0) (ENNReal.ofReal q) (ν.1.toMeasure.prod P)) ∧
      ∀ q : ℝ, 0 < q → ∀ n : ℕ, MemLp (fun z => D z.2 z.1) (ENNReal.ofReal q)
          ((volume.restrict (Icc (-(n : ℝ)) n)).prod (ν.1.toMeasure.prod P)) ∧
        MemLp H (ENNReal.ofReal q) ((volume.restrict (Icc (-(n : ℝ)) n)).prod (ν.1.toMeasure.prod P)) := by
  let f := φ.rescale ε
  have hf := (φ.rescale_properties_provider ε).1
  have hc := rescale_hasCompactSupport_provider φ ε
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  let k₀ := fun q : ℝ × C(ℝ≥0, ℝ) => pathKernel φ ε s T (PathLaws.brownianSegment T q.1 q.2)
  let k₁ := fun q : ℝ × C(ℝ≥0, ℝ) => pathKernelDerivative φ ε s T (PathLaws.brownianSegment T q.1 q.2)
  let k₂ := fun q : ℝ × C(ℝ≥0, ℝ) => frozenPathTest s T (deriv (deriv f))
    (hf'.continuous_deriv (by simp)) hc.deriv.deriv (PathLaws.brownianSegment T q.1 q.2)
  let Q₀ := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => GaussianAnalysis.basisSeriesRepresentative b S.W (k₀ (q.1, q.2.1)) q.2.2
  let Q₁ := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => GaussianAnalysis.basisSeriesRepresentative b S.W (k₁ (q.1, q.2.1)) q.2.2
  let Q₂ := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => GaussianAnalysis.basisSeriesRepresentative b S.W (k₂ (q.1, q.2.1)) q.2.2
  have mk₂ : Continuous k₂ := (continuous_frozenPathTest s T _ (contDiff_infty_iff_deriv.mp hf').2 hc.deriv.deriv).comp
    (continuous_brownianSegment_joint T)
  have mp : Measurable (fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) =>
      (PathLaws.brownianSegment T q.1 q.2.1, q.2.2)) :=
    (((continuous_brownianSegment_joint T).measurable.comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have mQ₀ : Measurable Q₀ := (pathWeight_joint_provider P S b φ ε s T).1.comp
    (f := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => (PathLaws.brownianSegment T q.1 q.2.1, q.2.2)) mp
  have mQ₁ : Measurable Q₁ := (pathWeight_joint_provider P S b φ ε s T).2.1.comp
    (f := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => (PathLaws.brownianSegment T q.1 q.2.1, q.2.2))
    mp
  have mQ₂ : Measurable Q₂ := (GaussianAnalysis.measurable_basisSeriesRepresentative_provider b S.W
    (fun i => S.white_noise.1 (b i))).comp
    (f := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => (k₂ (q.1, q.2.1), q.2.2))
    ((mk₂.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have hr₁ (x w) := (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b S.W S.white_noise (k₁ (x, w))).2.2
  have hr₂ (x w) := (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b S.W S.white_noise (k₂ (x, w))).2.2
  have hr₀ (x w) := (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b S.W S.white_noise (k₀ (x, w))).2.2
  have hq₁ (q : ℝ) (hq : 0 < q) (r : ℝ) := gaussian_spatial_memLp ν.1.toMeasure P S.W S.white_noise
    Q₁ mQ₁ k₁ hr₁ ((T : ℝ) * ∫ z, deriv f z ^ 2)
    (fun x w => (frozenPathTest_norm_sq s T _ _ _ _).2.le) q hq r
  have hq₂ (q : ℝ) (hq : 0 < q) (r : ℝ) := gaussian_spatial_memLp ν.1.toMeasure P S.W S.white_noise
    Q₂ mQ₂ k₂ hr₂ ((T : ℝ) * ∫ z, deriv (deriv f) z ^ 2)
    (fun x w => (frozenPathTest_norm_sq s T _ _ _ _).2.le) q hq r
  have mk₁ : Continuous k₁ := (pathKernel_continuity_provider φ ε s T).2.2.2.1.comp (continuous_brownianSegment_joint T)
  have hb₂ (x w) : ‖k₂ (x, w)‖ ^ 2 ≤ (T : ℝ) * ∫ z, deriv (deriv f) z ^ 2 :=
    (frozenPathTest_norm_sq s T _ _ _ _).2.le
  obtain ⟨N, N', mN, mN', hN, hdN, hNlocal, hpN, hrN⟩ := isonormal_kernel_c1_version
    ν.1.toMeasure P S.W S.white_noise k₀ k₁ k₂
    (fun w x => hasDerivAt_reference_test s T f hf hc w x)
    (fun w x => hasDerivAt_reference_test s T (deriv f) hf' hc.deriv w x)
    (fun w => mk₁.comp (continuous_id.prodMk continuous_const))
    (fun w => mk₂.comp (continuous_id.prodMk continuous_const))
    Q₀ Q₁ Q₂ mQ₀ mQ₁ mQ₂ hr₀ hr₁ hr₂ _ hb₂
  -- Apply the same Hilbert FTC construction to the initial component.
  obtain ⟨J, V, U, mJ, mV, mU, hJ, hdJ, hpJ, hrJ, hV₀, hVloc⟩ :=
    mollified_initial_kernel_c1_version P S φ ε T ν
  let d := (T : ℝ) * φ.covariance ε 0 / 2
  let A : C(ℝ≥0, ℝ) × Ω → C(ℝ, ℝ) := fun θ =>
    ⟨fun x => N θ x + J θ x - d, ((N θ).continuous.add (J θ).continuous).sub continuous_const⟩
  let D : C(ℝ≥0, ℝ) × Ω → C(ℝ, ℝ) := fun θ => N' θ + V θ
  let H := Q₂ + U
  have mA : Measurable A := ContinuousMap.measurable_iff_eval.mpr fun x =>
    (((ContinuousMap.measurable_eval x).comp mN).add
      ((ContinuousMap.measurable_eval x).comp mJ)).sub_const d
  have mD : Measurable D := ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval x).comp mN').add
      ((ContinuousMap.measurable_eval x).comp mV)
  have hNf : Measurable (fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => N' q.2 q.1) :=
    continuous_eval.measurable.comp ((mN'.comp measurable_snd).prodMk measurable_fst)
  have hrN' : (fun q => N' q.2 q.1) =ᵐ[(volume : Measure ℝ).prod (ν.1.toMeasure.prod P)] Q₁ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hNf mQ₁)).mpr
      (Filter.Eventually.of_forall fun x => (hrN x).mono fun θ hθ => hθ.2)
  have hD₀ (q : ℝ) (hq : 0 < q) : MemLp (fun θ => D θ 0) (ENNReal.ofReal q)
      (ν.1.toMeasure.prod P) := by
    have hn := gaussian_parameter_memLp P S.W S.white_noise ν.1.toMeasure
      (fun θ => Q₁ (0, θ)) (mQ₁.comp (f := fun θ => (0, θ)) measurable_prodMk_left)
      (fun w => k₁ (0, w)) (hr₁ 0) ((T : ℝ) * ∫ z, deriv f z ^ 2)
      (fun w => (frozenPathTest_norm_sq s T _ _ _ _).2.le) q hq
    have hn' : MemLp (fun θ => N' θ 0) (ENNReal.ofReal q) (ν.1.toMeasure.prod P) :=
      (memLp_congr_ae ((hrN 0).mono fun θ hθ => hθ.2)).mpr hn
    exact hn'.add (hV₀ q hq)
  refine ⟨A, D, H, mA, mD, mQ₂.add mU, ?_, ?_, ?_, ?_, hD₀, ?_⟩
  · intro θ
    exact ((hN θ).add (hJ θ)).sub contDiff_const
  · intro θ x
    exact ((hdN θ x).add (hdJ θ x)).sub_const d
  · filter_upwards [hpN, hrN 0, hNlocal, hpJ] with θ hp h0 hi hj
    intro x
    refine ⟨(hi 0 x).add (hj x).1, ?_⟩
    change N' θ x + V θ x = N' θ 0 + V θ 0 + ∫ y in 0..x, Q₂ (y, θ) + U (y, θ)
    rw [intervalIntegral.integral_add (hi 0 x) (hj x).1, hp x, h0.2, (hj x).2]
    ring
  · intro x
    filter_upwards [hrN x, hrJ x] with θ hθ hj
    refine ⟨?_, ?_⟩
    · change N θ x + J θ x - d = _
      rw [hθ.1, hj.1, pathWeight, (pathWeight_joint_provider P S b φ ε s T).2.2.2.2 _ θ.2 |>.2.2,
        ← Real.exp_add, Real.log_exp]
      change Q₀ (x, θ) + mollifiedHeight φ ε (S.B θ.2) (x + θ.1 T) - d =
        Q₀ (x, θ) - d + mollifiedHeight φ ε (S.B θ.2) (x + θ.1 T)
      ring
    · change N' θ x + V θ x = _
      rw [hθ.2, hj.2]
  · intro q hq n
    have hn : MemLp (fun z => N' z.2 z.1) (ENNReal.ofReal q)
        ((volume.restrict (Icc (-(n : ℝ)) n)).prod (ν.1.toMeasure.prod P)) :=
      (memLp_congr_ae (hrN'.filter_mono (ae_mono
        (Measure.prod_mono Measure.restrict_le_self le_rfl)))).mpr (hq₁ q hq n)
    exact ⟨hn.add (hVloc q hq n).1, (hq₂ q hq n).add (hVloc q hq n).2⟩

/-- The logarithmic path weight has a measurable C¹ version with compact
Gaussian moments of both spatial derivatives; [BI-5.2]. -/
theorem mollified_logWeight_c1 {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) :
    ∃ A D : C(ℝ≥0, ℝ) × Ω → C(ℝ, ℝ), ∃ H : ℝ × (C(ℝ≥0, ℝ) × Ω) → ℝ,
      Measurable A ∧ Measurable D ∧ Measurable H ∧
      (∀ θ, ContDiff ℝ 1 (A θ)) ∧ (∀ θ x, HasDerivAt (A θ : ℝ → ℝ) (D θ x) x) ∧
      (∀ᵐ θ ∂ν.1.toMeasure.prod P, ∀ x, IntervalIntegrable (fun y => H (y, θ)) volume 0 x ∧
        D θ x = D θ 0 + ∫ y in 0..x, H (y, θ)) ∧
      (∀ x, ∀ᵐ θ ∂ν.1.toMeasure.prod P,
        A θ x = Real.log (pathWeight S b φ ε s T (PathLaws.brownianSegment T x θ.1) θ.2) ∧
        D θ x = GaussianAnalysis.basisSeriesRepresentative b S.W
          (pathKernelDerivative φ ε s T (PathLaws.brownianSegment T x θ.1)) θ.2 +
          mollifiedSlope φ ε (S.B θ.2) (x + θ.1 T)) ∧
      MemLp (fun θ => D θ 0) 2 (ν.1.toMeasure.prod P) ∧
      ∀ n : ℕ, MemLp (fun q => D q.2 q.1) 4
          ((volume.restrict (Icc (-(n : ℝ)) n)).prod (ν.1.toMeasure.prod P)) ∧
        MemLp H 2 ((volume.restrict (Icc (-(n : ℝ)) n)).prod (ν.1.toMeasure.prod P)) := by
  obtain ⟨A, D, H, mA, mD, mH, hc, hd, hp, hr, h₀, hloc⟩ :=
    mollified_logWeight_c1_all_moments P S b φ ε s T ν
  refine ⟨A, D, H, mA, mD, mH, hc, hd, hp, hr, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_ofNat] using h₀ 2 (by norm_num)
  · intro n
    constructor
    · simpa only [ENNReal.ofReal_ofNat] using (hloc 4 (by norm_num) n).1
    · simpa only [ENNReal.ofReal_ofNat] using (hloc 2 (by norm_num) n).2

/-- The annealed weight moments remain integrable over each compact
interval of starts on the common Wiener space; [BI-5.2]. -/
theorem reference_weight_spatial_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (q : ℝ) (hq : 0 < q) :
    let L := fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => pathWeight S b φ ε s T
      (PathLaws.brownianSegment T z.1 z.2.1) z.2.2
    (∀ x, MemLp (fun θ => L (x, θ)) (ENNReal.ofReal q) (ν.1.toMeasure.prod P)) ∧
    ∀ n : ℕ, MemLp L (ENNReal.ofReal q)
      ((volume.restrict (Icc (-(n : ℝ)) n)).prod (ν.1.toMeasure.prod P)) := by
  let L := fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => pathWeight S b φ ε s T
    (PathLaws.brownianSegment T z.1 z.2.1) z.2.2
  have mL : Measurable L := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1.comp
    (f := fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => (PathLaws.brownianSegment T z.1 z.2.1, z.2.2))
    (((continuous_brownianSegment_joint T).measurable.comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have nL (x θ) : 0 ≤ L (x, θ) := ((pathWeight_joint_provider P S b φ ε s T).2.2.2.2 _ _).2.1.le
  let M := fun x : ℝ => Real.exp ((q ^ 2 - q) * (T : ℝ) * φ.covariance ε 0 / 2) *
    (4 * Real.exp ((q ^ 2 / 2) * |x| + (q ^ 2 / 2) ^ 2 * (T : ℝ) / 2))
  have hsection (x : ℝ) : Integrable (fun θ => L (x, θ) ^ q) (ν.1.toMeasure.prod P) ∧
      (∫ θ, L (x, θ) ^ q ∂ν.1.toMeasure.prod P) ≤ M x := by
    have hs : MeasurePreserving (PathLaws.brownianSegment T x) ν.1.toMeasure (referencePathLaw ν T x) :=
      ⟨PathLaws.measurable_segment T x, rfl⟩
    have hmp := hs.prod (MeasurePreserving.id P)
    have hg : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => pathWeight S b φ ε s T z.1 z.2 ^ q) :=
      (pathWeight_joint_provider P S b φ ε s T).2.2.2.1.pow_const q
    have hh := pathWeight_annealed_moment P S b φ ε hε s T hT ν x q
    refine ⟨hmp.integrable_comp_of_integrable hh.1, ?_⟩
    have hmeas : AEStronglyMeasurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
        pathWeight S b φ ε s T z.1 z.2 ^ q) (Measure.map (Prod.map (PathLaws.brownianSegment T x) id) (ν.1.toMeasure.prod P)) := by
      rw [hmp.map_eq]
      exact hg.aestronglyMeasurable
    have heq := integral_map hmp.measurable.aemeasurable hmeas
    rw [hmp.map_eq] at heq
    exact heq.symm.trans_le hh.2
  have hmem (μ : Measure (ℝ × (C(ℝ≥0, ℝ) × Ω))) (hi : Integrable (fun z => L z ^ q) μ) :
      MemLp L (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff mL.aestronglyMeasurable
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_of_nonneg (nL _ _), ENNReal.toReal_ofReal hq.le] using hi
  refine ⟨?_, ?_⟩
  · intro x
    apply (integrable_norm_rpow_iff (mL.comp (f := fun θ => (x, θ)) measurable_prodMk_left).aestronglyMeasurable
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top).mp
    simpa only [Function.comp_apply, Real.norm_of_nonneg (nL _ _), ENNReal.toReal_ofReal hq.le] using (hsection x).1
  · intro n
    apply hmem
    apply (integrable_prod_iff (mL.pow_const q).aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun x => (hsection x).1, ?_⟩
    have hMc : Continuous M := by fun_prop
    apply hMc.integrableOn_Icc.mono' (mL.pow_const q).aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with x
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (nL x _) q)]
    rw [Real.norm_of_nonneg (integral_nonneg fun θ => Real.rpow_nonneg (nL x θ) q)]
    exact (hsection x).2

end KPZInvariance
