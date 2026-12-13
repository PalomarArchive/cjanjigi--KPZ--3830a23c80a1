module

public import KPZInvariance.FourPath.DriftUniform.HeatConvolution

@[expose] public section

/-! # Heat-time changes of variables and integral estimates, [BI-4.6] -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution
attribute [local instance] Measure.Subtype.measureSpace

namespace KPZInvariance.DriftUniformAux

/-- Positive heat times up to `q` push forward to `(0,q]`; this identifies
the time measure in the differentiated Duhamel formula of [BI-4.6]. -/
theorem heat_time_map (q : ℝ≥0) :
    MeasurePreserving (Subtype.val : Ioi (0 : ℝ) → ℝ)
      ((volume : Measure (Ioi (0 : ℝ))).restrict {v | v.1 ≤ (q : ℝ)})
      (volume.restrict (Ioc 0 (q : ℝ))) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  have h := Measure.restrict_map (μ := (volume : Measure (Ioi (0 : ℝ))))
    (s := Iic (q : ℝ)) measurable_subtype_coe measurableSet_Iic
  change ((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ) |>.map Subtype.val).restrict
      (Iic (q : ℝ)) = _ at h
  rw [map_comap_subtype_coe measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Iic] at h
  have hs : Iic (q : ℝ) ∩ Ioi 0 = Ioc 0 (q : ℝ) := by
    ext v
    exact and_comm
  rw [hs] at h
  exact h.symm

/-- Change the positive-time carrier in the differentiated Duhamel integral
without imposing measurability away from `(0,q]`; [BI-4.6]. -/
theorem positive_time_transfer (q : ℝ≥0) (f : ℝ → ℝ)
    (hf : Integrable (fun u : Iic q => f u.1)
      ((PathLaws.occupationTimeMeasure q).restrict {u : Iic q | 0 < u.1})) :
    Integrable (fun v : Ioi (0 : ℝ) => f v.1)
      ((volume : Measure (Ioi (0 : ℝ))).restrict {v | v.1 ≤ (q : ℝ)}) ∧
    (∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ (q : ℝ)}, f v.1) =
      ∫ u : Iic q in {u | 0 < u.1}, f u.1 ∂PathLaws.occupationTimeMeasure q := by
  have he₁ : MeasurableEmbedding (fun u : Iic q => (u.1 : ℝ)) :=
    (NNReal.isClosedEmbedding_coe.comp isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have he₂ : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hp₁ := DriftHeatAux.positive_time_map q
  have hp₂ := heat_time_map q
  have hreal : Integrable f (volume.restrict (Ioc 0 (q : ℝ))) :=
    (hp₁.integrable_comp_emb he₁).mp hf
  refine ⟨(hp₂.integrable_comp_emb he₂).mpr hreal, ?_⟩
  exact ((he₂.integral_map f).symm.trans
    (by rw [hp₂.map_eq, ← hp₁.map_eq])).trans (he₁.integral_map f)

/-- Reflect the Gaussian coordinate formula to the `x-z` kernel convention
in the differentiated Duhamel formula; [BI-4.6]. -/
theorem gaussian_score_reflection (v : ℝ) (hv : 0 < v)
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4)
    (hi : Integrable (fun z : EuclideanSpace ℝ (Fin 4) => (z i / v) * f (x + z))
      (multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ)))) :
    Integrable (fun z : Fin 4 → ℝ => GaussianAnalysis.productGaussianDensityDeriv v hv i z *
      f (x - WithLp.toLp 2 z)) ∧
    (∫ z : EuclideanSpace ℝ (Fin 4), (z i / v) * f (x + z)
      ∂multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))) =
      ∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensityDeriv v hv i z *
        f (x - WithLp.toLp 2 z) := by
  have hr := density_integrable_of_gaussian v hv
    (fun z => (z i / v) * f (x + z)) (by fun_prop) hi
  have he (z : Fin 4 → ℝ) : GaussianAnalysis.productGaussianDensity v hv (-z) *
      (((WithLp.toLp 2 (-z)) i / v) * f (x + WithLp.toLp 2 (-z))) =
      GaussianAnalysis.productGaussianDensityDeriv v hv i z * f (x - WithLp.toLp 2 z) := by
    rw [density_neg, WithLp.toLp_neg, ← sub_eq_add_neg]
    unfold GaussianAnalysis.productGaussianDensityDeriv
    simp only [PiLp.neg_apply]
    ring
  refine ⟨hr.1.comp_neg.congr (ae_of_all _ he), ?_⟩
  rw [hr.2, ← integral_neg_eq_self]
  exact integral_congr_ae (ae_of_all _ he)

/-- Feynman–Kac expectations depend only on the two coefficient functions;
this identifies the smooth-data witnesses used in [BI-4.6]. -/
theorem feynmanKac_congr (D E : PathLaws.SmoothFeynmanKacData (Fin 4))
    (hV : ∀ y, D.potential y = E.potential y)
    (hG : ∀ y, D.terminalLog y = E.terminalLog y)
    (μ : Measure (Fin 4 → C(ℝ≥0, ℝ))) (q : ℝ≥0) (x : EuclideanSpace ℝ (Fin 4)) :
    PathLaws.feynmanKac μ D q x = PathLaws.feynmanKac μ E q x := by
  exact PathLaws.feynmanKac_congr hV hG μ q x

/-- The short-time derivative majorant integrates to twice the square root;
this is the time factor in the segment estimate of [BI-4.6]. -/
theorem heat_time_sqrt (q : ℝ≥0) :
    IntegrableOn (fun v : Ioi (0 : ℝ) => 1 / Real.sqrt v.1)
      {v | v.1 ≤ (q : ℝ)} volume ∧
    (∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ (q : ℝ)}, 1 / Real.sqrt v.1) = 2 * Real.sqrt q := by
  obtain ⟨hi, hb⟩ := integral_inv_sqrt (q : ℝ) q.2
  have hb' : (∫ v : ℝ in Ioc 0 (q : ℝ), 1 / Real.sqrt v) = 2 * Real.sqrt q := by
    convert! (intervalIntegral.integral_of_le (μ := volume)
      (f := fun v : ℝ => 1 / Real.sqrt v) q.2).symm.trans hb using 1
  have hm := heat_time_map q
  have hem : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  refine ⟨(hm.integrable_comp_emb hem).mpr hi.1, ?_⟩
  have hh := hem.integral_map (μ := (volume : Measure (Ioi (0 : ℝ))).restrict
    {v | v.1 ≤ (q : ℝ)}) (fun v : ℝ => 1 / Real.sqrt v)
  rw [hm.map_eq] at hh
  exact hh.symm.trans hb'

/-- Away from time zero, the long-time heat derivative majorant integrates
to the logarithm in [BI-4.6]. -/
theorem heat_time_inv (δ T : ℝ≥0) (hδ : 0 < δ) (hδT : δ ≤ T) :
    IntegrableOn (fun v : Ioi (0 : ℝ) => (v.1)⁻¹)
      {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (T : ℝ)} volume ∧
    (∫ v : Ioi (0 : ℝ) in {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (T : ℝ)}, (v.1)⁻¹) =
      Real.log ((T : ℝ) / (δ : ℝ)) := by
  have hd : (0 : ℝ) < δ := hδ
  have hT : (0 : ℝ) < T := hδ.trans_le hδT
  have hi : IntervalIntegrable (fun v : ℝ => v⁻¹) volume (δ : ℝ) T :=
    intervalIntegral.intervalIntegrable_inv (fun v hv => by
      rw [uIcc_of_le (show (δ : ℝ) ≤ T from hδT)] at hv
      exact (hd.trans_le hv.1).ne') continuousOn_id
  have hem : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hm := (heat_time_map T).restrict_preimage_emb hem (Ioi (δ : ℝ))
  rw [Measure.restrict_restrict measurableSet_Ioi,
    Measure.restrict_restrict (measurableSet_Ioi.preimage measurable_subtype_coe)] at hm
  have hs : Ioi (δ : ℝ) ∩ Ioc 0 (T : ℝ) = Ioc (δ : ℝ) T := by
    ext v
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hd.trans h.1, h.2⟩⟩
  rw [hs] at hm
  change MeasurePreserving (Subtype.val : Ioi (0 : ℝ) → ℝ)
    ((volume : Measure (Ioi (0 : ℝ))).restrict {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (T : ℝ)})
    (volume.restrict (Ioc (δ : ℝ) T)) at hm
  refine ⟨(hm.integrable_comp_emb hem).mpr hi.1, ?_⟩
  have he := hem.integral_map (μ := (volume : Measure (Ioi (0 : ℝ))).restrict
    {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (T : ℝ)}) (fun v : ℝ => v⁻¹)
  rw [hm.map_eq] at he
  rw [← he, ← intervalIntegral.integral_of_le (show (δ : ℝ) ≤ T from hδT)]
  exact integral_inv_of_pos hd hT

/-- An exponential spatial envelope can be factored out of a signed heat
derivative integral, using the source's displacement convention; [BI-4.6]. -/
theorem kernel_exp_majorant (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (hε : (ε : ℝ) ≤ 1) (v : ℝ) (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4)
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) (hf : Continuous f)
    (P : ℝ) (hP : 0 ≤ P) (hbound : ∀ y, |f y| ≤ P * Real.exp (2 * ∑ j : Fin 4, |y j|))
    (L : ℝ)
    (hi : Integrable (fun z : Fin 4 → ℝ => |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
      Real.exp (2 * ∑ j : Fin 4, |z j|) * fourPathPotential φ ε (x - WithLp.toLp 2 z)))
    (hb : (∫ z : Fin 4 → ℝ, |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
      Real.exp (2 * ∑ j : Fin 4, |z j|) * fourPathPotential φ ε (x - WithLp.toLp 2 z)) ≤ L) :
    Integrable (fun z : Fin 4 → ℝ => GaussianAnalysis.productGaussianDensityDeriv v hv i z *
      fourPathPotential φ ε (x - WithLp.toLp 2 z) * f (x - WithLp.toLp 2 z)) ∧
    (∫ z : Fin 4 → ℝ, |GaussianAnalysis.productGaussianDensityDeriv v hv i z *
      fourPathPotential φ ε (x - WithLp.toLp 2 z) * f (x - WithLp.toLp 2 z)|) ≤
        (P * Real.exp (2 * ∑ j : Fin 4, |x j|)) * L := by
  let A := P * Real.exp (2 * ∑ j : Fin 4, |x j|)
  let m := fun z : Fin 4 → ℝ => |GaussianAnalysis.productGaussianDensityDeriv v hv i z| *
    Real.exp (2 * ∑ j : Fin 4, |z j|) * fourPathPotential φ ε (x - WithLp.toLp 2 z)
  have hA : 0 ≤ A := mul_nonneg hP (Real.exp_pos _).le
  have hVcont := (fourPathPotential_smooth_provider φ ε hε).continuous
  have hdcont : Continuous (GaussianAnalysis.productGaussianDensityDeriv (n := 4) v hv i) := by
    unfold GaussianAnalysis.productGaussianDensityDeriv GaussianAnalysis.productGaussianDensity gaussianPDFReal
    fun_prop
  have hs (z : Fin 4 → ℝ) : (∑ j : Fin 4, |(x - WithLp.toLp 2 z) j|) ≤
      (∑ j : Fin 4, |x j|) + ∑ j : Fin 4, |z j| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      have hh := abs_add_le (x j) (-z j)
      rw [abs_neg] at hh
      convert! hh using 1
  have hp (z : Fin 4 → ℝ) : |GaussianAnalysis.productGaussianDensityDeriv v hv i z *
      fourPathPotential φ ε (x - WithLp.toLp 2 z) * f (x - WithLp.toLp 2 z)| ≤ A * m z := by
    have hfz : |f (x - WithLp.toLp 2 z)| ≤ A * Real.exp (2 * ∑ j : Fin 4, |z j|) := by
      apply (hbound _).trans
      dsimp only [A]
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs z])) hP
    have hVn := fourPathPotential_nonneg_provider φ ε hε (x - WithLp.toLp 2 z)
    rw [abs_mul, abs_mul, abs_of_nonneg hVn]
    convert mul_le_mul_of_nonneg_left hfz (mul_nonneg
      (abs_nonneg (GaussianAnalysis.productGaussianDensityDeriv v hv i z)) hVn) using 1
    dsimp only [m]
    ring
  have hfi : Integrable (fun z : Fin 4 → ℝ => GaussianAnalysis.productGaussianDensityDeriv v hv i z *
      fourPathPotential φ ε (x - WithLp.toLp 2 z) * f (x - WithLp.toLp 2 z)) :=
    (hi.const_mul A).mono' (by fun_prop)
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hp z)
  refine ⟨hfi, ?_⟩
  exact (integral_mono hfi.abs (hi.const_mul A) hp).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb hA)

/-- Split the differentiated heat integral at `δ`, and subtract only in
the short-time piece; this is the triangle-inequality step of [BI-4.6]. -/
theorem heat_integral_split_bound (q δ : ℝ≥0)
    (F B D : Ioi (0 : ℝ) → ℝ)
    (hF : IntegrableOn F {v | v.1 ≤ (q : ℝ)} volume)
    (hB : IntegrableOn B {v | v.1 ≤ (q : ℝ)} volume)
    (hD : IntegrableOn D {v | v.1 ≤ (q : ℝ)} volume)
    (hsplit : ∀ v : Ioi (0 : ℝ), v.1 ≤ (q : ℝ) → F v = B v + D v)
    (S R L : ℝ)
    (hS : (∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)}, |B v|) ≤ S)
    (hR : (∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)}, |D v|) ≤ R)
    (hL : (∫ v : Ioi (0 : ℝ) in {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (q : ℝ)}, |F v|) ≤ L) :
    |∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ (q : ℝ)}, F v| ≤ S + R + L := by
  let A := {v : Ioi (0 : ℝ) | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)}
  let Z := {v : Ioi (0 : ℝ) | (δ : ℝ) < v.1 ∧ v.1 ≤ (q : ℝ)}
  have hA : MeasurableSet A := measurableSet_le measurable_subtype_coe measurable_const
  have hZ : MeasurableSet Z := by dsimp only [Z]; measurability
  have hsub : A ⊆ {v : Ioi (0 : ℝ) | v.1 ≤ (q : ℝ)} :=
    fun _ hv => hv.trans (show ((min q δ : ℝ≥0) : ℝ) ≤ q from min_le_left _ _)
  have hdis : Disjoint A Z := Set.disjoint_left.mpr fun v hv h' =>
    (not_lt_of_ge (hv.trans (show ((min q δ : ℝ≥0) : ℝ) ≤ δ from min_le_right _ _))) h'.1
  have hUnion : A ∪ Z = {v : Ioi (0 : ℝ) | v.1 ≤ (q : ℝ)} := by
    ext v
    constructor
    · rintro (hv | hv)
      · exact hsub hv
      · exact hv.2
    · intro hv
      by_cases hd : v.1 ≤ (δ : ℝ)
      · exact Or.inl (by change v.1 ≤ ((min q δ : ℝ≥0) : ℝ); rw [NNReal.coe_min]; exact le_min hv hd)
      · exact Or.inr ⟨lt_of_not_ge hd, hv⟩
  have hiAF := hF.mono_set hsub
  have hiZF : IntegrableOn F Z volume := hF.mono_set (fun _ hv => hv.2)
  have hiAB := hB.mono_set hsub
  have hiAD := hD.mono_set hsub
  have he : (∫ v in A, F v) = (∫ v in A, B v) + ∫ v in A, D v := by
    rw [← integral_add hiAB hiAD]
    exact setIntegral_congr_fun hA fun v hv => hsplit v (hsub hv)
  rw [← hUnion, setIntegral_union hdis hZ hiAF hiZF, he]
  calc
    _ ≤ |∫ v in A, B v| + |∫ v in A, D v| + |∫ v in Z, F v| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ S + R + L := add_le_add
      (add_le_add (abs_integral_le_integral_abs.trans hS) (abs_integral_le_integral_abs.trans hR))
      (abs_integral_le_integral_abs.trans hL)

end KPZInvariance.DriftUniformAux
