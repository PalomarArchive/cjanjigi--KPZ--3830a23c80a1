module

public import GreensCDRP.WalshChaos.ChaosMomentSections
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.MeasureTheory.BoxDensity
public import GreensCDRP.MeasureTheory.SectionLift
public import GreensCDRP.Noise.SigmaBasic

/-! # Elementary approximation for chaos sections (`eq:SHEchaos`) -/

@[expose] public section

namespace GreensCDRP.ChaosMoment

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- Approximation of a sectionwise integral by elementary sums with coefficients in `L^r`, from a
bound for `I_k` on time-ordered kernels (`eq:SHEchaos`, `lem:mombd`). -/
theorem exists_tendsto_of_sections {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SigmaFinite P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G) (k : ℕ)
    (Ik : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hIk : IsMultipleWienerIntegral P W k Ik) (r c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hA : ∀ F : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
      (∀ᵐ u ∂(volume : Measure (Fin k → ℝ × ℝ)), ¬ StrictMono (fun i => (u i).1) → F u = 0) →
      eLpNorm (Ik F : Ω → ℝ) r P ^ 2 ≤ c * eLpNorm (F : (Fin k → ℝ × ℝ) → ℝ) 2 volume ^ 2)
    (F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))
    (hF : ∀ᵐ v ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ¬ (s < (v 0).1 ∧ StrictMono fun i => (v i).1) → F v = 0)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hX : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∃ Fy : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
      ((Fy : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        fun u => (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
      ((fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, y)) =ᵐ[P] (Ik Fy : Ω → ℝ))) :
    ∃ Xn : ℕ → Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
      (∀ n, Xn n ∈ Submodule.span ℝ (walshElementaryIntegrands P s G r)) ∧
      Tendsto (fun n => walshMNormSq P r (Xn n - X)) atTop (𝓝 0) := by
  have hψ := measurePreserving_snoc k
  obtain ⟨T, hT⟩ : ∃ T : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)) →ₗᵢ[ℝ]
      Lp ℝ 2 ((volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))),
      T = Lp.compMeasurePreservingₗᵢ ℝ _ hψ := ⟨_, rfl⟩
  have hTcoe : ∀ g : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ((T g : Lp ℝ 2 ((volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)))) :
        (Fin k → ℝ × ℝ) × (ℝ × ℝ) → ℝ)
        =ᵐ[(volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))]
        fun q => (g : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) q.1 q.2) := by
    intro g
    rw [hT]
    exact Lp.coeFn_compMeasurePreserving g hψ
  obtain ⟨Φ₀, hsec, htens⟩ := exists_sectionwise_lift (volume : Measure (Fin k → ℝ × ℝ)) P Ik
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)) →L[ℝ]
      Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))), Φ = Φ₀.comp T.toContinuousLinearMap :=
    ⟨_, rfl⟩
  -- The sections of `Φ g` are `I_k(g(Fin.snoc · y))`.
  have hΦsec : ∀ g : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∃ Gy : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
        ((Gy : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
          fun u => (g : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
        ((fun ω => (Φ g : Ω × (ℝ × ℝ) → ℝ) (ω, y)) =ᵐ[P] (Ik Gy : Ω → ℝ)) := by
    intro g
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
      (ν := (volume : Measure (Fin k → ℝ × ℝ)))).quasiMeasurePreserving.ae (hTcoe g)
    filter_upwards [hsec (T g), Measure.ae_ae_of_ae_prod hswap] with y hy hy2
    obtain ⟨Gy, hGy, hΦy⟩ := hy
    refine ⟨Gy, ?_, ?_⟩
    · filter_upwards [hGy, hy2] with u h1 h2
      rw [h1]
      exact h2
    · rw [hΦ]
      exact hΦy
  -- `X = Φ F`.
  have hXΦ : X = Φ F := by
    refine eq_of_ae_section_eq P X (Φ F) ?_
    filter_upwards [hX, hΦsec F] with y h1 h2
    obtain ⟨A, hA1, hA2⟩ := h1
    obtain ⟨B, hB1, hB2⟩ := h2
    have hAB : A = B := Lp.ext (hA1.trans hB1.symm)
    rw [hAB] at hA2
    exact hA2.trans hB2.symm
  -- The time-ordered kernels form a submodule.
  let V : Submodule ℝ (Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))) :=
    { carrier := {g | ∀ᵐ v ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
        ¬ StrictMono (fun i => (v i).1) → (g : (Fin (k + 1) → ℝ × ℝ) → ℝ) v = 0}
      add_mem' := by
        intro g g' hg hg'
        filter_upwards [hg, hg', Lp.coeFn_add g g'] with v h1 h2 h3 hnot
        rw [h3, Pi.add_apply, h1 hnot, h2 hnot, add_zero]
      zero_mem' := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))] with v hv _
        rw [hv, Pi.zero_apply]
      smul_mem' := by
        intro a g hg
        filter_upwards [hg, Lp.coeFn_smul a g] with v h1 h2 hnot
        rw [h2, Pi.smul_apply, h1 hnot, smul_zero] }
  -- Box indicators inside the chronological set: time-ordered, and `Φ` maps them to elementary
  -- integrands with coefficients in `L^r`.
  have hbox : {g : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)) |
      ∃ a b : Fin (k + 1) → ℝ × ℝ,
        (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆
          {v | s < (v 0).1 ∧ StrictMono fun i => (v i).1} ∧
        (g : (Fin (k + 1) → ℝ × ℝ) → ℝ) =ᵐ[volume]
          (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2).indicator
            (fun _ => (1 : ℝ))} ⊆
      ((V ⊓ (Submodule.span ℝ (walshElementaryIntegrands P s G r)).comap Φ.toLinearMap :
        Submodule ℝ (Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))) :
          Set (Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))) := by
    rintro g ⟨a, b, hsub, hg⟩
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · show ∀ᵐ v ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
        ¬ StrictMono (fun i => (v i).1) → (g : (Fin (k + 1) → ℝ × ℝ) → ℝ) v = 0
      filter_upwards [hg] with v hv hnot
      rw [hv]
      exact Set.indicator_of_notMem (fun hvb => hnot (hsub hvb).2) _
    rw [Submodule.mem_comap]
    by_cases hne : ∀ i, (a i).1 < (b i).1 ∧ (a i).2 < (b i).2
    swap
    · -- An empty box: `g = 0`.
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      have hempty : (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) =
          ∅ := by
        rw [Set.univ_pi_eq_empty_iff]
        refine ⟨i, ?_⟩
        rw [Set.prod_eq_empty_iff, Set.Ioc_eq_empty_iff, Set.Ioc_eq_empty_iff]
        by_cases h : (a i).1 < (b i).1
        · exact Or.inr (not_lt.2 (hi h))
        · exact Or.inl h
      have hg0 : g = 0 := by
        refine Lp.ext (hg.trans ?_)
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))] with p hp
        rw [hp, hempty, Set.indicator_empty, Pi.zero_apply]
      rw [hg0, map_zero]
      exact Submodule.zero_mem _
    -- A nonempty box: its corners and the chronological order.
    have hR : ∀ i, MeasurableSet (Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) :=
      fun i => measurableSet_Ioc.prod measurableSet_Ioc
    have hRf : ∀ i, (volume : Measure (ℝ × ℝ))
        (Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ≠ ⊤ :=
      fun i => volume_Ioc_prod_ne_top (a i).1 (b i).1 measure_Ioc_lt_top.ne
    -- Chronology separates the nonempty cells and bounds the first endpoint.
    obtain ⟨hs0, hle⟩ := chronological_box_bounds s a b hne (fun _ hp => hsub hp)
    have hsa : ∀ i, s ≤ (a i).1 := by
      intro i
      rcases eq_or_ne i 0 with rfl | hi
      · exact hs0
      · exact hs0.trans ((hne 0).1.le.trans (hle 0 i (Fin.pos_iff_ne_zero.2 hi)))
    have hsL : ∀ i : Fin k, s < (a (Fin.last k)).1 := fun i =>
      (hsa i.castSucc).trans_lt ((hne i.castSucc).1.trans_le
        (hle i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)))
    -- The cells are pairwise disjoint.
    have hdisj : Pairwise (Function.onFun Disjoint
        fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact Set.disjoint_prod.2 (Or.inl (Set.Ioc_disjoint_Ioc.2
          ((min_le_left _ _).trans ((hle i j h).trans (le_max_right _ _)))))
      · exact Set.disjoint_prod.2 (Or.inl (Set.Ioc_disjoint_Ioc.2
          ((min_le_right _ _).trans ((hle j i h).trans (le_max_left _ _)))))
    have hdisj' : Pairwise (Function.onFun Disjoint
        fun i : Fin k => Set.Ioc (a i.castSucc).1 (b i.castSucc).1 ×ˢ
          Set.Ioc (a i.castSucc).2 (b i.castSucc).2) :=
      fun i j hij => hdisj ((Fin.castSucc_injective k).ne hij)
    have hAp' : (volume : Measure (Fin k → ℝ × ℝ))
        (Set.univ.pi fun i : Fin k => Set.Ioc (a i.castSucc).1 (b i.castSucc).1 ×ˢ
          Set.Ioc (a i.castSucc).2 (b i.castSucc).2) ≠ ⊤ := by
      rw [volume_pi_pi]
      exact ENNReal.prod_ne_top fun i _ => hRf i.castSucc
    -- The coefficient `∏_{i < k} W(1_{R_i})`.
    obtain ⟨Y, hY⟩ : ∃ Y : Ω → ℝ, Y = fun ω => ∏ i : Fin k,
        W (indicatorConstLp 2 (hR i.castSucc) (hRf i.castSucc) (1 : ℝ)) ω := ⟨_, rfl⟩
    have has : s ≤ (a (Fin.last k)).1 := hsa (Fin.last k)
    have hYG : Measurable[G (a (Fin.last k)).1 has] Y := by
      rw [hY]
      refine Finset.measurable_prod (m := G _ has) Finset.univ fun i _ => ?_
      have hband : indicatorConstLp 2 (hR i.castSucc) (hRf i.castSucc) (1 : ℝ) ∈
          timeBandL2 (s : EReal) ((a (Fin.last k)).1 : EReal)
            (EReal.coe_lt_coe_iff.2 (hsL i)) := by
        refine Noise.indicatorConstLp_mem_timeBandL2 _ _ _ fun p hp => ⟨?_, ?_⟩
        · exact EReal.coe_le_coe_iff.2 ((hsa i.castSucc).trans (Set.mem_prod.1 hp).1.1.le)
        · exact EReal.coe_le_coe_iff.2 ((Set.mem_prod.1 hp).1.2.trans
            (hle i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)))
      exact (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ _ hband).mono
        (hG.2.2.1 _ (hsL i)) le_rfl
    have hIkbox := hIk (fun i : Fin k => Set.Ioc (a i.castSucc).1 (b i.castSucc).1 ×ˢ
      Set.Ioc (a i.castSucc).2 (b i.castSucc).2) (fun i => hR i.castSucc)
      (fun i => hRf i.castSucc) hAp' hdisj'
    have hIkY : (Ik (indicatorConstLp 2 (MeasurableSet.univ_pi fun i => hR i.castSucc) hAp'
        (1 : ℝ)) : Ω → ℝ) =ᵐ[P] Y := by
      rw [hY]
      exact hIkbox
    -- The first `k` factors form a time-ordered box, so the coefficient is in `L^r`.
    have hbox'o : ∀ᵐ u ∂(volume : Measure (Fin k → ℝ × ℝ)), ¬ StrictMono (fun i => (u i).1) →
        (indicatorConstLp 2 (MeasurableSet.univ_pi fun i => hR i.castSucc) hAp' (1 : ℝ) :
          (Fin k → ℝ × ℝ) → ℝ) u = 0 := by
      filter_upwards [indicatorConstLp_coeFn (p := 2)
        (hs := MeasurableSet.univ_pi fun i => hR i.castSucc) (hμs := hAp') (c := (1 : ℝ))]
        with u hu hnot
      rw [hu]
      refine Set.indicator_of_notMem (fun hub => hnot ?_) _
      have hmem : Fin.snoc (α := fun _ => ℝ × ℝ) u (b (Fin.last k)) ∈
          (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) := by
        rw [Set.mem_univ_pi]
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
          exact ⟨⟨(hne _).1, le_rfl⟩, ⟨(hne _).2, le_rfl⟩⟩
        · rw [Fin.snoc_castSucc]
          exact Set.mem_univ_pi.1 hub j
      exact strictMono_of_snoc u _ (hsub hmem).2
    have hfin := hA _ hbox'o
    have hlt : eLpNorm (Ik (indicatorConstLp 2 (MeasurableSet.univ_pi fun i => hR i.castSucc)
        hAp' (1 : ℝ)) : Ω → ℝ) r P ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.top_pow two_ne_zero] at hfin
      exact ENNReal.mul_ne_top hc (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top _)) (top_le_iff.1 hfin)
    have hYr : MemLp Y r P :=
      MemLp.ae_eq hIkY (memLp_iff.2 hlt.lt_top)
    -- `Φ g` is the elementary integrand `Y 1_{R_k}`.
    have hTg : ((T g : Lp ℝ 2 ((volume : Measure (Fin k → ℝ × ℝ)).prod
        (volume : Measure (ℝ × ℝ)))) : (Fin k → ℝ × ℝ) × (ℝ × ℝ) → ℝ)
        =ᵐ[(volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))]
        fun q => ((indicatorConstLp 2 (MeasurableSet.univ_pi fun i => hR i.castSucc) hAp'
          (1 : ℝ) : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))) : (Fin k → ℝ × ℝ) → ℝ) q.1 *
          (Set.Ioc (a (Fin.last k)).1 (b (Fin.last k)).1 ×ˢ
            Set.Ioc (a (Fin.last k)).2 (b (Fin.last k)).2).indicator (fun _ => (1 : ℝ)) q.2 := by
      filter_upwards [hTcoe g, hψ.quasiMeasurePreserving.ae_eq_comp hg,
        Measure.quasiMeasurePreserving_fst.ae_eq_comp
          (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ_pi fun i => hR i.castSucc)
            (hμs := hAp') (c := (1 : ℝ)))] with q h1 h2 h3
      rw [h1]
      refine h2.trans ?_
      simp only [Function.comp_apply] at h3 ⊢
      rw [h3]
      exact indicator_pi_snoc (fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) q.1 q.2
    have hΦg : ((Φ g : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        fun q => Y q.1 * (Set.Ioc (a (Fin.last k)).1 (b (Fin.last k)).1 ×ˢ
          Set.Ioc (a (Fin.last k)).2 (b (Fin.last k)).2).indicator (fun _ => (1 : ℝ)) q.2 := by
      filter_upwards [htens _ _ (hR (Fin.last k)) (T g) hTg,
        Measure.quasiMeasurePreserving_fst.ae_eq_comp hIkY] with q h1 h2
      simp only [Function.comp_apply] at h2
      rw [hΦ, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, h1, h2]
    exact Submodule.subset_span (mem_walshElementarySet_of_ae_eq P s G r _ (a (Fin.last k)).1
      (b (Fin.last k)).1 has (Set.Ioc (a (Fin.last k)).2 (b (Fin.last k)).2) Y (hR (Fin.last k))
      (hRf (Fin.last k)) (hne (Fin.last k)).1 hYG hYr hΦg)
  -- Density of the box indicators (X1b).
  have hO : IsOpen {v : Fin (k + 1) → ℝ × ℝ | s < (v 0).1 ∧ StrictMono fun i => (v i).1} := by
    have h : {v : Fin (k + 1) → ℝ × ℝ | s < (v 0).1 ∧ StrictMono fun i => (v i).1} =
        {v | s < (v 0).1} ∩ ⋂ i : Fin k, {v | (v i.castSucc).1 < (v i.succ).1} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Fin.strictMono_iff_lt_succ]
    rw [h]
    refine (isOpen_lt continuous_const ?_).inter (isOpen_iInter_of_finite fun i => isOpen_lt ?_ ?_)
    all_goals fun_prop
  have hcl : F ∈ closure ((V ⊓
      (Submodule.span ℝ (walshElementaryIntegrands P s G r)).comap Φ.toLinearMap :
      Submodule ℝ (Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))) :
        Set (Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))) := by
    have h := mem_topologicalClosure_span_box_indicator (k + 1) _ hO F hF
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h
    exact closure_mono (SetLike.coe_subset_coe.2 (Submodule.span_le.2 hbox)) h
  obtain ⟨Fn, hFn, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have hFV : F ∈ V := by
    show ∀ᵐ v ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ¬ StrictMono (fun i => (v i).1) → (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) v = 0
    filter_upwards [hF] with v hv hnot
    exact hv fun h => hnot h.2
  refine ⟨fun n => Φ (Fn n), fun n => Submodule.mem_comap.1 (Submodule.mem_inf.1 (hFn n)).2, ?_⟩
  -- `‖Φ F_n - X‖²_{M,r} ≤ c ‖F_n - F‖² → 0`.
  have hb : ∀ n, walshMNormSq P r (Φ (Fn n) - X) ≤
      c * eLpNorm ((Fn n - F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))) :
        (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ^ 2 := by
    intro n
    rw [hXΦ, ← map_sub]
    exact walshMNormSq_le_of_sections P k Ik r c hc hA (Fn n - F)
      (V.sub_mem (Submodule.mem_inf.1 (hFn n)).1 hFV) _ (hΦsec _)
  have hconv : Tendsto (fun n => c * eLpNorm ((Fn n - F : Lp ℝ 2
      (volume : Measure (Fin (k + 1) → ℝ × ℝ))) : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ^ 2)
      atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' Fn F).1 hlim
    have h2 : Tendsto (fun n => eLpNorm ((Fn n - F : Lp ℝ 2
        (volume : Measure (Fin (k + 1) → ℝ × ℝ))) : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume)
        atTop (𝓝 0) :=
      h1.congr fun n => (eLpNorm_congr_ae (Lp.coeFn_sub (Fn n) F)).symm
    have h3 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) h2) (Or.inr hc)
    rwa [zero_pow two_ne_zero, mul_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => zero_le) hb

end GreensCDRP.ChaosMoment

end
