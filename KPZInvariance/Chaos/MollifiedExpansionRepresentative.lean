module

public import KPZInvariance.Chaos.MollifiedExpansionKernel
public import Mathlib.Analysis.InnerProductSpace.Subspace

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- A joint L² kernel has a measurable L²-valued family of sections; [BI-6.1]. Exceptional sections are discarded only
on a null set. -/
theorem exists_kernel_fiber_family {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    [SigmaFinite P]
    (n : ℕ)
    (G : Lp ℝ 2 (P.prod (volume : Measure (Fin n → ℝ × ℝ)))) :
    ∃ F : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P,
      ∀ᵐ ω ∂P, (F ω : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume] fun z => G (ω, z) := by
  classical
  let μ := (volume : Measure (Fin n → ℝ × ℝ))
  let D := {ω | MemLp (fun z => G (ω, z)) 2 μ}
  have hsq (ω : Ω) : eLpNorm (fun z => G (ω, z)) 2 μ = (∫⁻ z, ‖G (ω, z)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
    by
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        ((Lp.stronglyMeasurable G).comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hD : MeasurableSet D := by
    change MeasurableSet {ω | eLpNorm (fun z => G (ω, z)) 2 μ < ∞}
    simp_rw [hsq]
    exact measurableSet_lt
      ((((Lp.stronglyMeasurable G).measurable.enorm.pow_const (2 : ℝ)).lintegral_prod_right').pow_const _)
      measurable_const
  have hDae : ∀ᵐ ω ∂P, ω ∈ D := by
    filter_upwards [(Lp.memLp G).integrable_sq.prod_right_ae] with ω hω
    exact (memLp_two_iff_integrable_sq
          ((Lp.stronglyMeasurable G).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr
      hω
  let g : Ω × (Fin n → ℝ × ℝ) → ℝ := (Prod.fst ⁻¹' D).indicator (G : Ω × (Fin n → ℝ × ℝ) → ℝ)
  have hg : StronglyMeasurable g := (Lp.stronglyMeasurable G).indicator (hD.preimage measurable_fst)
  have hgm (ω : Ω) : MemLp (fun z => g (ω, z)) 2 μ := by
    by_cases hω : ω ∈ D
    · have hm : MemLp (fun z => G (ω, z)) 2 μ := hω
      simpa only [g, Set.indicator_of_mem (show (ω, _) ∈ Prod.fst ⁻¹' D from hω)] using hm
    · have he : (fun z => g (ω, z)) = 0 := funext fun z =>
        Set.indicator_of_notMem (show (ω, z) ∉ Prod.fst ⁻¹' D from hω) _
      rw [he]
      exact MemLp.zero
  let H (ω : Ω) := (hgm ω).toLp (fun z => g (ω, z))
  have hH : StronglyMeasurable H := GreensCDRP.stronglyMeasurable_toLp_fibers μ g hg.measurable hgm
  have hn : eLpNorm g 2 (P.prod μ) = eLpNorm H 2 P :=
    GaussianAnalysis.eLpNorm_joint_l2_representative P μ H hH.aestronglyMeasurable g hg
      (Eventually.of_forall fun ω => (hgm ω).coeFn_toLp.symm)
  have hm : MemLp H 2 P := by
    change eLpNorm H 2 P < ∞
    rw [← hn]
    exact (Lp.memLp G).indicator (hD.preimage measurable_fst)
  refine ⟨hm.toLp H, ?_⟩
  filter_upwards [hm.coeFn_toLp, hDae] with ω hω hgood
  rw [hω]
  filter_upwards [(hgm ω).coeFn_toLp] with z hz
  exact hz.trans (Set.indicator_of_mem (show (ω, z) ∈ Prod.fst ⁻¹' D from hgood) _)

/-- Uncurrying is a linear isometry from Bochner L² into joint L², with sectionwise representatives; [BI-6.1]. -/
theorem exists_l2_uncurry_isometry {Ω Ξ : Type*}
    [MeasurableSpace Ω]
    [MeasurableSpace Ξ]
    (P : Measure Ω)
    [SigmaFinite P]
    (Q : Measure Ξ)
    [SigmaFinite Q] :
    ∃ U : Lp (Lp ℝ 2 Q) 2 P →ₗᵢ[ℝ] Lp ℝ 2 (P.prod Q),
      ∀ F, ∀ᵐ ω ∂P, (fun z => U F (ω, z)) =ᵐ[Q] (F ω : Ξ → ℝ) := by
  classical
  let μ := Q
  -- Choose joint representatives of the identity operator on the inner L² space.
  choose r hr hm hs hb using fun F : Lp (Lp ℝ 2 μ) 2 P =>
    GaussianAnalysis.exists_parameterized_l2_image_provider P μ (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) (F : Ω → Lp ℝ 2 μ) (Lp.memLp F)
  let R (F : Lp (Lp ℝ 2 μ) 2 P) := (hm F).toLp (r F)
  have hR (F : Lp (Lp ℝ 2 μ) 2 P) : ∀ᵐ ω ∂P, (fun z => R F (ω, z)) =ᵐ[μ] (F ω : (Ξ) → ℝ) := by
    have hcoe : (R F : Ω × (Ξ) → ℝ) =ᵐ[P.prod μ] r F := (hm F).coeFn_toLp
    filter_upwards [Measure.ae_ae_of_ae_prod hcoe, hs F] with ω hω hω'
    exact Filter.EventuallyEq.trans hω hω'
  have hext (F G : Lp ℝ 2 (P.prod μ)) (h : ∀ᵐ ω ∂P, (fun z => F (ω, z)) =ᵐ[μ] fun z => G (ω, z)) : F = G := by
    apply Lp.ext
    exact (Measure.ae_prod_iff_ae_ae
          (measurableSet_eq_fun (Lp.stronglyMeasurable F).measurable (Lp.stronglyMeasurable G).measurable)).mpr
      h
  let U : Lp (Lp ℝ 2 μ) 2 P →ₗᵢ[ℝ] Lp ℝ 2 (P.prod μ) :=
    { toFun := R
      map_add' := by
        intro F G
        apply hext
        filter_upwards [hR (F + G), hR F, hR G, Lp.coeFn_add F G, Measure.ae_ae_of_ae_prod (Lp.coeFn_add (R F) (R G))]
          with ω hfg hf hg ha hb
        rw [ha] at hfg
        filter_upwards [hfg, hf, hg, hb, Lp.coeFn_add (F ω) (G ω)] with z hfg hf hg hb ha
        simp only [hfg, hb, Pi.add_apply, ha, hf, hg]
      map_smul' := by
        intro c F
        change R (c • F) = c • R F
        apply hext
        filter_upwards [hR (c • F), hR F, Lp.coeFn_smul c F, Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c (R F))] with ω
          hcf hf ha hb
        rw [ha] at hcf
        filter_upwards [hcf, hf, hb, Lp.coeFn_smul c (F ω)] with z hcf hf hb ha
        simp only [hcf, hb, Pi.smul_apply, ha, hf]
      norm_map' := by
        intro F
        have hn :=
          GaussianAnalysis.eLpNorm_joint_l2_representative P μ (F : Ω → Lp ℝ 2 μ) (Lp.aestronglyMeasurable F) (r F)
            (hr F) (hs F)
        change ‖(hm F).toLp (r F)‖ = ‖F‖
        rw [Lp.norm_toLp, Lp.norm_def]
        exact congrArg ENNReal.toReal hn }
  exact ⟨U, hR⟩

/-- Fubini identifies nested and joint L² kernels isometrically, with sectionwise agreement of their representatives;
[BI-6.1]. -/
theorem exists_nestedKernelL2_equiv {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    [SigmaFinite P]
    (n : ℕ) :
    ∃ E : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P ≃ₗᵢ[ℝ] Lp ℝ 2 (P.prod (volume : Measure (Fin n → ℝ × ℝ))),
      ∀ F, ∀ᵐ ω ∂P, (fun z => E F (ω, z)) =ᵐ[volume] (F ω : (Fin n → ℝ × ℝ) → ℝ) := by
  obtain ⟨U, hU⟩ := exists_l2_uncurry_isometry P (volume : Measure (Fin n → ℝ × ℝ))
  -- Measurable fibers make the Fubini isometry onto this separable kernel space.
  have hsurj : Function.Surjective U := by
    intro G
    obtain ⟨F, hF⟩ := exists_kernel_fiber_family P n G
    refine ⟨F, Lp.ext ?_⟩
    apply (Measure.ae_prod_iff_ae_ae
          (measurableSet_eq_fun (Lp.stronglyMeasurable (U F)).measurable (Lp.stronglyMeasurable G).measurable)).mpr
    filter_upwards [hU F, hF] with ω hω hω'
    exact Filter.EventuallyEq.trans hω hω'
  exact ⟨LinearIsometryEquiv.ofSurjective U hsurj, hU⟩

/-- A joint scalar kernel depending on an initial random element yields an initial-measurable L²-valued representative
whenever one exists; [BI-6.1]. -/
theorem aestronglyMeasurable_of_kernel_rep {Ω A : Type*}
    [MeasurableSpace Ω]
    [MeasurableSpace A]
    (P : Measure Ω)
    (B : Ω → A)
    (n : ℕ)
    (f : A × (Fin n → ℝ × ℝ) → ℝ)
    (hf : Measurable f)
    (K : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
    (hK : ∀ᵐ ω ∂P, (K ω : (Fin n → ℝ × ℝ) → ℝ) =ᵐ[volume] fun z => f (B ω, z)) :
    AEStronglyMeasurable[MeasurableSpace.comap B inferInstance] (K : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) P := by
  classical
  let μ := (volume : Measure (Fin n → ℝ × ℝ))
  let D := {a | MemLp (fun z => f (a, z)) 2 μ}
  have hnorm (a : A) :
      eLpNorm (fun z => f (a, z)) 2 μ = (∫⁻ z, ‖f (a, z)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hf.comp measurable_prodMk_left).aestronglyMeasurable
  have hD : MeasurableSet D := by
    change MeasurableSet {a | eLpNorm (fun z => f (a, z)) 2 μ < ∞}
    simp_rw [hnorm]
    exact measurableSet_lt ((hf.enorm.pow_const (2 : ℝ)).lintegral_prod_right'.pow_const _) measurable_const
  let g : A × (Fin n → ℝ × ℝ) → ℝ := (Prod.fst ⁻¹' D).indicator f
  have hg : Measurable g := hf.indicator (hD.preimage measurable_fst)
  have hgm (a : A) : MemLp (fun z => g (a, z)) 2 μ := by
    by_cases ha : a ∈ D
    · have hm : MemLp (fun z => f (a, z)) 2 μ := ha
      simpa only [g, Set.indicator_of_mem (show (a, _) ∈ Prod.fst ⁻¹' D from ha)] using hm
    · have he : (fun z => g (a, z)) = 0 := funext fun z =>
        Set.indicator_of_notMem (show (a, z) ∉ Prod.fst ⁻¹' D from ha) _
      rw [he]
      exact MemLp.zero
  let H (a : A) := (hgm a).toLp (fun z => g (a, z))
  have hH : StronglyMeasurable H := GreensCDRP.stronglyMeasurable_toLp_fibers μ g hg hgm
  refine ⟨H ∘ B, hH.comp_measurable (measurable_iff_comap_le.mpr le_rfl), ?_⟩
  filter_upwards [hK] with ω hω
  have hgood : B ω ∈ D := (memLp_congr_ae hω).mp (Lp.memLp (K ω))
  apply Lp.ext
  filter_upwards [hω, (hgm (B ω)).coeFn_toLp] with z hz hz'
  exact hz.trans (hz'.trans (Set.indicator_of_mem (show (B ω, z) ∈ Prod.fst ⁻¹' D from hgood) f)).symm

/-- Independent sigma-algebras identify the diagonal sample with the product of their restricted laws, as used in
[BI-6.1]. -/
theorem measurePreserving_independent_diagonal {Ω : Type*}
    (m₁ m₂ : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    (h₁ : m₁ ≤ m₀)
    (h₂ : m₂ ≤ m₀)
    (hi : ProbabilityTheory.Indep m₁ m₂ P) :
    @MeasurePreserving Ω (Ω × Ω) m₀ (@MeasurableSpace.prod Ω Ω m₁ m₂) (fun ω => (ω, ω)) P
      (@Measure.prod Ω Ω m₁ m₂ (P.trim h₁) (P.trim h₂)) := by
  let : MeasurableSpace (Ω × Ω) := @MeasurableSpace.prod Ω Ω m₁ m₂
  have hm : @Measurable Ω (Ω × Ω) m₀ (@MeasurableSpace.prod Ω Ω m₁ m₂) (fun ω => (ω, ω)) :=
    (measurable_id'' h₁).prodMk (measurable_id'' h₂)
  refine ⟨hm, ?_⟩
  apply Measure.ext_prod (mα := m₁) (mβ := m₂)
  intro A B hA hB
  rw
    [Measure.map_apply hm (@MeasurableSet.prod Ω Ω m₁ m₂ A B hA hB),
      @Measure.prod_prod Ω Ω m₁ m₂ (P.trim h₁) (P.trim h₂) inferInstance A B, trim_measurableSet_eq h₁ hA,
      trim_measurableSet_eq h₂ hB]
  exact (hi.indepSet_of_measurableSet hA hB).measure_inter_eq_mul

/-- Each deterministic multiple integral is measurable with respect to its driving noise sigma-algebra; the disjoint-box
rule and L² density supply this fact in [BI-6.1]. -/
theorem multipleIntegral_aestronglyMeasurable_noise {Ω : Type*}
    [m₀ : MeasurableSpace Ω]
    (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (n : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : GreensCDRP.IsMultipleWienerIntegral P W n I)
    (g : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) :
    AEStronglyMeasurable[MeasurableSpace.comap (fun ω h => W h ω) inferInstance] (I g : Ω → ℝ) P := by
  let m := MeasurableSpace.comap (fun ω h => W h ω) inferInstance
  let : MeasurableSpace Ω := m₀
  have hm : m ≤ m₀ := (measurable_pi_iff.mpr hW.1).comap_le
  let D := (lpMeas ℝ ℝ m 2 P).comap I.toLinearMap
  have hclosed : IsClosed (D : Set (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))) :=
    (isClosed_aestronglyMeasurable hm).preimage I.continuous
  have hd :=
    GaussianAnalysis.dense_span_offDiagonal_indicator (volume : Measure (ℝ × ℝ))
      GreensCDRP.GaussianAdapters.volume_plane_splits n
  have hsub :
      Submodule.span ℝ
        {g : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) |
          ∃ (A : Fin n → Set (ℝ × ℝ))
          (hA : ∀ i, MeasurableSet (A i))
          (_ : ∀ i, volume (A i) ≠ ∞)
          (hAp : (volume : Measure (Fin n → ℝ × ℝ)) (Set.univ.pi A) ≠ ∞),
            Pairwise (Function.onFun Disjoint A) ∧
            g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)}
        ≤ D := by
    apply Submodule.span_le.mpr
    rintro g ⟨A, hA, hAf, hAp, hp, rfl⟩
    have hnoise :     @Measurable Ω (Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → ℝ) m inferInstance (fun ω h => W h ω) :=
      measurable_iff_comap_le.mpr le_rfl
    exact ((Finset.stronglyMeasurable_fun_prod Finset.univ fun i _ =>
      ((measurable_pi_apply _).comp hnoise).stronglyMeasurable).aestronglyMeasurable).congr (hI A hA hAf hAp hp).symm
  have hdD : Dense (D : Set (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))) := hd.mono hsub
  change g ∈ (D : Set (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))))
  rw [← hclosed.closure_eq]
  exact hdD g

/-- A bounded operator applied before Fubini preserves elementary tensor representatives; [BI-6.1]. -/
theorem uncurry_compLp_smul_ae {A B E : Type*}
    [mA : MeasurableSpace A]
    [mB : MeasurableSpace B]
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (P : Measure A)
    [SigmaFinite P]
    (Q : Measure B)
    [SigmaFinite Q]
    (U : Lp (Lp ℝ 2 Q) 2 P →ₗᵢ[ℝ] Lp ℝ 2 (P.prod Q))
    (hU : ∀ F, ∀ᵐ a ∂P, (fun b => U F (a, b)) =ᵐ[Q] (F a : B → ℝ))
    (T : E →L[ℝ] Lp ℝ 2 Q)
    (F : Lp E 2 P)
    (a : Lp ℝ 2 P)
    (g : E)
    (hF : (F : A → E) =ᵐ[P] fun ω => a ω • g) : (U (T.compLp F) : A × B → ℝ) =ᵐ[P.prod Q] fun q => a q.1 * T g q.2 := by
  apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun (Lp.stronglyMeasurable (U (T.compLp F))).measurable
            (((Lp.stronglyMeasurable a).comp_measurable measurable_fst).mul
                ((Lp.stronglyMeasurable (T g)).comp_measurable measurable_snd)).measurable)).mpr
  filter_upwards [hU (T.compLp F), T.coeFn_compLp F, hF] with ω h1 h2 h3
  rw [h2, h3, map_smul] at h1
  filter_upwards [h1, Lp.coeFn_smul (a ω) (T g)] with z hz hs
  simp only [hz, hs, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply]

/-- Product Fubini followed by independent diagonal evaluation defines the common isometric multiplication operator used
in [BI-6.1]. -/
noncomputable def independentKernelMultiplication {Ω : Type*}
    (m₁ m₂ : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    (h₁ : m₁ ≤ m₀)
    (h₂ : m₂ ≤ m₀)
    (hi : ProbabilityTheory.Indep m₁ m₂ P) : lpMeas (lpMeas ℝ ℝ m₂ 2 P) ℝ m₁ 2 P →ₗᵢ[ℝ] Lp ℝ 2 P := by
  let : Fact (m₂ ≤ m₀) := ⟨h₂⟩
  let : MeasurableSpace (Ω × Ω) := @MeasurableSpace.prod Ω Ω m₁ m₂
  let H := lpMeas ℝ ℝ m₂ 2 P
  let Q₁ := P.trim h₁
  let Q₂ := P.trim h₂
  let T₁ := lpMeasToLpTrimLie H ℝ 2 P h₁
  let T₂ := lpMeasToLpTrimLie ℝ ℝ 2 P h₂
  let U := (@exists_l2_uncurry_isometry Ω Ω m₁ m₂ Q₁ inferInstance Q₂ inferInstance).choose
  let C := T₂.toLinearIsometry.toContinuousLinearMap.compLpL 2 Q₁
  have hd := measurePreserving_independent_diagonal m₁ m₂ P h₁ h₂ hi
  let V := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ (fun ω => (ω, ω)) hd
  let L :=
    V.toContinuousLinearMap.comp (U.toContinuousLinearMap.comp (C.comp T₁.toLinearIsometry.toContinuousLinearMap))
  have hnorm (K : lpMeas H ℝ m₁ 2 P) : ‖L K‖ = ‖K‖ := by
    change ‖V (U (C (T₁ K)))‖ = ‖K‖
    calc
      _ = ‖U (C (T₁ K))‖ := V.norm_map _
      _ = ‖C (T₁ K)‖ := U.norm_map _
      _ = ‖T₁ K‖ := norm_compLp_isometry (mA := m₁) Q₁ T₂.toLinearIsometry (T₁ K)
      _ = ‖K‖ := T₁.norm_map K
  exact { toLinearMap := L.toLinearMap, norm_map' := hnorm }

/-- Independent initial and noise sigma-algebras give an isometric multiplication action on initial-measurable
noise-valued L² kernels; [BI-6.1]. The tensor rule is proved by product Fubini and independence. -/
theorem exists_independent_kernel_multiplication {Ω : Type*}
    (m₁ m₂ : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    (h₁ : m₁ ≤ m₀)
    (h₂ : m₂ ≤ m₀)
    (hi : ProbabilityTheory.Indep m₁ m₂ P) :
    ∃ D : lpMeas (lpMeas ℝ ℝ m₂ 2 P) ℝ m₁ 2 P →ₗᵢ[ℝ] Lp ℝ 2 P,
      ∀ (a : lpMeas ℝ ℝ m₁ 2 P) (g : lpMeas ℝ ℝ m₂ 2 P) (K : lpMeas (lpMeas ℝ ℝ m₂ 2 P) ℝ m₁ 2 P),
        ((K.1 : Ω → lpMeas ℝ ℝ m₂ 2 P) =ᵐ[P] fun ω => (a.1 : Ω → ℝ) ω • g) → (D K : Ω → ℝ) =ᵐ[P] fun ω =>
          (a.1 : Ω → ℝ) ω * (g.1 : Ω → ℝ) ω := by
  let : Fact (m₂ ≤ m₀) := ⟨h₂⟩
  let : MeasurableSpace (Ω × Ω) := @MeasurableSpace.prod Ω Ω m₁ m₂
  let H := lpMeas ℝ ℝ m₂ 2 P
  let Q₁ := P.trim h₁
  let Q₂ := P.trim h₂
  let T₁ := lpMeasToLpTrimLie H ℝ 2 P h₁
  let T₂ := lpMeasToLpTrimLie ℝ ℝ 2 P h₂
  let U := (@exists_l2_uncurry_isometry Ω Ω m₁ m₂ Q₁ inferInstance Q₂ inferInstance).choose
  have hU := (@exists_l2_uncurry_isometry Ω Ω m₁ m₂ Q₁ inferInstance Q₂ inferInstance).choose_spec
  let C := T₂.toLinearIsometry.toContinuousLinearMap.compLpL 2 Q₁
  have hd := measurePreserving_independent_diagonal m₁ m₂ P h₁ h₂ hi
  refine ⟨independentKernelMultiplication m₁ m₂ P h₁ h₂ hi, ?_⟩
  intro a g K hK
  let a₁ := lpMeasToLpTrimLie ℝ ℝ 2 P h₁ a
  have ha : (a₁ : Ω → ℝ) =ᵐ[P] (a.1 : Ω → ℝ) := lpMeasToLpTrim_ae_eq h₁ a
  have hg : (T₂ g : Ω → ℝ) =ᵐ[P] (g.1 : Ω → ℝ) := lpMeasToLpTrim_ae_eq h₂ g
  have hK₁ : (T₁ K : Ω → H) =ᵐ[Q₁] fun ω => a₁ ω • g := by
    apply (Lp.stronglyMeasurable (T₁ K)).ae_eq_trim_of_stronglyMeasurable h₁ ((Lp.stronglyMeasurable a₁).smul_const g)
    filter_upwards [lpMeasToLpTrim_ae_eq h₁ K, hK, ha] with ω hk hk' haω
    exact hk.trans (hk'.trans (congrArg (fun r => r • g) haω.symm))
  have hjoint :=
    uncurry_compLp_smul_ae (mA := m₁) (mB := m₂) Q₁ Q₂ U hU T₂.toLinearIsometry.toContinuousLinearMap (T₁ K) a₁ g hK₁
  filter_upwards [Lp.coeFn_compMeasurePreserving (U (C (T₁ K))) hd, hd.quasiMeasurePreserving.ae hjoint, ha, hg] with ω
    h1 h2 h3 h4
  exact h1.trans (h2.trans (congrArg₂ (· * ·) h3 h4))

/-- Independent multiplication preserves mixed kernel inner products; [BI-6.1]. -/
theorem independent_kernel_inner {Ω : Type*}
    (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω]
    (P : Measure Ω)
    (B : Ω → C(ℝ, ℝ))
    (D : lpMeas (lpMeas ℝ ℝ m 2 P) ℝ (MeasurableSpace.comap B inferInstance) 2 P →ₗᵢ[ℝ] Lp ℝ 2 P)
    (n j : ℕ)
    (N : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] lpMeas ℝ ℝ m 2 P)
    (M : Lp ℝ 2 (volume : Measure (Fin j → ℝ × ℝ)) →L[ℝ] lpMeas ℝ ℝ m 2 P)
    (F : initialChronologicalKernelSpace P B n)
    (G : initialChronologicalKernelSpace P B j) :
    Integrable (fun ω => inner ℝ (N (F.1 ω)).1 (M (G.1 ω)).1) P ∧
    inner ℝ (D (initialChronologicalLift P B n N F)) (D (initialChronologicalLift P B j M G)) =
      ∫ ω, inner ℝ (N (F.1 ω)).1 (M (G.1 ω)).1 ∂P := by
  have hxy :
      (fun ω => inner ℝ ((initialChronologicalLift P B n N F).1 ω) ((initialChronologicalLift P B j M G).1 ω)) =ᵐ[P]
        fun ω => inner ℝ (N (F.1 ω)).1 (M (G.1 ω)).1 := by
    filter_upwards [initialChronologicalLift_coe P B n N F, initialChronologicalLift_coe P B j M G] with ω h1 h2
    rw [h1, h2]
    rfl
  refine
    ⟨(L2.integrable_inner (initialChronologicalLift P B n N F).1 (initialChronologicalLift P B j M G).1).congr hxy, ?_⟩
  refine (LinearIsometry.inner_map_map (𝕜 := ℝ)
    (E := lpMeas (lpMeas ℝ ℝ m 2 P) ℝ (MeasurableSpace.comap B inferInstance) 2 P)
    (E' := Lp ℝ 2 P) D _ _).trans ?_
  change inner ℝ (initialChronologicalLift P B n N F).1 (initialChronologicalLift P B j M G).1 = _
  rw [L2.inner_def]
  exact integral_congr_ae hxy

/-- Fubini and separation of time and space give a unique isometric uncurrying between the random chronological carrier
and the joint initial-kernel carrier; [BI-6.1]. Agreement is sectionwise almost everywhere; no joint measurability of the raw
nested L² representatives is asserted. Both changing and limiting kernels enter the same random-kernel action. -/
theorem exists_initialKernelL2_uncurry_provider {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    [SigmaFinite P]
    (n : ℕ) :
    ∃! E : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P ≃ₗᵢ[ℝ]
        RandomInitialKernelL2 P n,
      ∀ F, ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
        E F ((ω, fun i => (z i).1), fun i => (z i).2) =
          (F : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ω z := by
  classical
  obtain ⟨U, hU⟩ := exists_nestedKernelL2_equiv P n
  let e : (Ω × (Fin n → ℝ × ℝ)) ≃ᵐ ((Ω × (Fin n → ℝ)) × (Fin n → ℝ)) :=
    ((MeasurableEquiv.refl Ω).prodCongr (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).trans
      (MeasurableEquiv.prodAssoc (α := Ω) (β := Fin n → ℝ) (γ := Fin n → ℝ)).symm
  -- Separate time and space, and reassociate the probability coordinate.
  have he : MeasurePreserving e (P.prod volume) ((P.prod volume).prod volume) :=
    (measurePreserving_prodAssoc P (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ))).symm.comp
      ((MeasurePreserving.id P).prod (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)))
  let V₀ : RandomInitialKernelL2 P n →ₗᵢ[ℝ] Lp ℝ 2 (P.prod (volume : Measure (Fin n → ℝ × ℝ))) :=
    Lp.compMeasurePreservingₗᵢ ℝ e he
  have hsurj : Function.Surjective V₀ := by
    intro H
    refine ⟨Lp.compMeasurePreserving e.symm he.symm H, ?_⟩
    apply Lp.ext
    filter_upwards
      [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm he.symm H) he,
        he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving H he.symm)]
      with q hq hq'
    exact hq.trans (hq'.trans (congrArg (fun q => H q) (e.symm_apply_apply q)))
  let V := LinearIsometryEquiv.ofSurjective V₀ hsurj
  have hV (H : RandomInitialKernelL2 P n) :
      ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume, V H (ω, z) = H ((ω, fun i => (z i).1), fun i => (z i).2) :=
    Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving H he)
  let E := U.trans V.symm
  have hE (F : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P) :
      ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume, E F ((ω, fun i => (z i).1), fun i => (z i).2) = F ω z := by
    have heq : V (E F) = U F := V.apply_symm_apply (U F)
    filter_upwards [hV (E F), hU F] with ω hω hω'
    rw [heq] at hω
    filter_upwards [hω, hω'] with z hz hz'
    exact hz.symm.trans hz'
  refine ⟨E, hE, ?_⟩
  -- Sectionwise agreement determines the joint class, hence the equivalence uniquely.
  intro E' hE'
  apply LinearIsometryEquiv.ext
  intro F
  apply V.injective
  apply Lp.ext
  apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun (Lp.stronglyMeasurable (V (E' F))).measurable
            (Lp.stronglyMeasurable (V (E F))).measurable)).mpr
  filter_upwards [hV (E' F), hV (E F), hE' F, hE F] with ω h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
  exact hz1.trans (hz3.trans (hz4.symm.trans hz2.symm))

/-- The literal coordinatewise mollification is the accepted A2 convolution on K14b's joint kernel space; [BI-6.1]. The
only kernel premise identifies an arbitrary L² representative with `K_n^{gε}`. The convolution and endpoint
integrability are conclusions, including at order zero. -/
theorem convolveSpatialL2_initialChaosKernel_provider {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω)
    [IsProbabilityMeasure P]
    [P.IsComplete]
    (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (n : ℕ)
    (s : ℝ)
    (T : {a : ℝ // 0 < a})
    (x : ℝ)
    (F : RandomInitialKernelL2 P n)
    (hF :
      ∀ᵐ q : (Ω × (Fin n → ℝ)) × (Fin n → ℝ) ∂(P.prod volume).prod volume,
        ∃ hb :
          Integrable
            (fun y =>
                GreensCDRP.rhoK n s y (s + T) x (fun i => (q.1.2 i, q.2 i)) * mollifiedInitialProfile φ ε (S.B q.1.1) y),
          F q = initialChaosKernel n s T x (mollifiedInitialProfile φ ε (S.B q.1.1)) q.1.2 q.2 hb) :
    ∀ᵐ q : (Ω × (Fin n → ℝ)) × (Fin n → ℝ)
      ∂(P.prod volume).prod volume,
      ∃ hb : ∀ u : Fin n → ℝ, Integrable (fun y =>
        GreensCDRP.rhoK n s y (s + T) x (fun i => (q.1.2 i, u i)) *
          mollifiedInitialProfile φ ε (S.B q.1.1) y),
      ∃ hc : Integrable (fun u : Fin n → ℝ =>
        initialChaosKernel n s T x (mollifiedInitialProfile φ ε (S.B q.1.1))
          q.1.2 u (hb u) * ∏ i, φ.rescale ε (u i - q.2 i)),
      φ.convolveSpatialL2 (P.prod (volume : Measure (Fin n → ℝ))) n ε F q =
        mollifiedInitialChaosKernel φ ε n s T x
          (mollifiedInitialProfile φ ε (S.B q.1.1)) q.1.2 q.2 hb hc := by
  -- Brownian growth makes every spatially shifted endpoint integral finite.
  have hB := brownian_ae_linear_envelope_provider P S
  have hBq :=
      (Measure.quasiMeasurePreserving_fst (μ := P.prod (volume : Measure (Fin n → ℝ)))
          (ν := (volume : Measure (Fin n → ℝ)))).ae
      ((Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure (Fin n → ℝ)))).ae hB)
  have hsec := Measure.ae_ae_of_ae_prod hF
  have hsecq :=
      (Measure.quasiMeasurePreserving_fst (μ := P.prod (volume : Measure (Fin n → ℝ)))
          (ν := (volume : Measure (Fin n → ℝ)))).ae
      hsec
  have hconv := (φ.convolveSpatialL2_integral_provider (P.prod (volume : Measure (Fin n → ℝ))) n ε F).2.2
  filter_upwards [hBq, hsecq, hconv] with q hBω hFq hconvq
  let hb (u : Fin n → ℝ) := mollifiedInitialProfile_endpoint_integrable φ ε (S.B q.1.1) hBω n s T x q.1.2 u
  let K (u : Fin n → ℝ) := initialChaosKernel n s T x (mollifiedInitialProfile φ ε (S.B q.1.1)) q.1.2 u (hb u)
  -- Pull representative agreement through the measure-preserving spatial reflection.
  have hFv : (fun v : Fin n → ℝ => F (q.1, q.2 - v)) =ᵐ[volume] fun v => K (q.2 - v) := by
    filter_upwards [(Measure.measurePreserving_sub_left volume q.2).quasiMeasurePreserving.ae hFq] with v hv
    obtain ⟨hv, heq⟩ := hv
    exact heq
  let C (v : Fin n → ℝ) := (∏ i, φ.rescale ε (v i)) * K (q.2 - v)
  have hCeq : (fun v : Fin n → ℝ => (∏ i, φ.rescale ε (v i)) * F (q.1, q.2 - v)) =ᵐ[volume] C := by
    filter_upwards [hFv] with v hv
    exact congrArg ((∏ i, φ.rescale ε (v i)) * ·) hv
  have hC : Integrable C := hconvq.1.congr hCeq
  let D (u : Fin n → ℝ) := K u * ∏ i, φ.rescale ε (u i - q.2 i)
  -- Evenness turns the translation average into the literal coordinatewise convolution.
  have heq (u : Fin n → ℝ) : C (q.2 - u) = D u := by
    dsimp only [C, D]
    rw [sub_sub_cancel, mul_comm]
    apply congrArg (K u * ·)
    apply Finset.prod_congr rfl
    intro i _
    change φ.rescale ε (q.2 i - u i) = φ.rescale ε (u i - q.2 i)
    rw [← neg_sub (u i) (q.2 i)]
    exact (φ.rescale_properties_provider ε).2.1 _
  have hc : Integrable D := by simpa only [heq] using hC.comp_sub_left q.2
  refine ⟨hb, hc, ?_⟩
  change φ.convolveSpatialL2 (P.prod volume) n ε F q = ∫ u, D u
  calc
    _ = ∫ v, C v := hconvq.2.trans (integral_congr_ae hCeq)
    _ = ∫ u, D u := by
      rw [← integral_sub_left_eq_self C volume q.2]
      exact integral_congr_ae (Eventually.of_forall heq)

end KPZInvariance
end
