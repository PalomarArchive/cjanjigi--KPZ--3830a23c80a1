module

public import GreensCDRP.MeasureTheory.FinSnoc
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
import GreensCDRP.MeasureTheory.SectionLift
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Walsh.Defs
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The sectionwise multiple integral along `Fin.snoc`, and boxes

Interface of helper item X3a (Run 035 plan revision 2.1, §4.3, row X3a; the part of H4 on boxes).
Let `I_k` and `I_{k+1}` be multiple Wiener–Itô integrals of orders `k` and `k + 1` and `J` a Walsh
integral from time `s` for a compatible filtration `G`. Split a point of `(ℝ²)^{k+1}` as
`Fin.snoc u y` with `u ∈ (ℝ²)^k` and `y ∈ ℝ²` its last (latest-time) pair.
* There is a continuous linear `Φ : L²((ℝ²)^{k+1}) → L²(ℙ ⊗ dr dz)` that applies `I_k` to the
  sections: for almost every `y`, `(Φ F)(·, y) = I_k(F(Fin.snoc · y))` almost surely. It is the
  sectionwise lift of `I_k` (X2b) composed with the transport of `L²((ℝ²)^{k+1})` to
  `L²((ℝ²)^k × ℝ²)` along the measure-preserving map `(u, y) ↦ Fin.snoc u y`.
* On the indicator of a half-open box `∏_i (a_i, b_i] × (c_i, d_i]` inside the chronological set
  `{s < t_1 < ⋯ < t_{k+1}}`, `Φ` gives the elementary integrand with coefficient
  `∏_{i < k} W(1_{(a_i, b_i] × (c_i, d_i]})` (measurable for `G_{a_k}`) on the last cell, so it lies
  in `𝒫₂`, and its Walsh integral is `∏_{i ≤ k} W(1_{(a_i, b_i] × (c_i, d_i]}) = I_{k+1}(1_box)`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- X3a: for multiple Wiener–Itô integrals `I_k`, `I_{k+1}` and a Walsh integral `J` from `s` for
a filtration `G` compatible with `W`, there is a continuous linear map
`Φ : L²((ℝ²)^{k+1}) → L²(ℙ ⊗ dr dz)` such that
* for almost every `y ∈ ℝ²`, `(Φ F)(·, y) = I_k(F_y)` almost surely, where `F_y ∈ L²((ℝ²)^k)` is
  the section `u ↦ F(Fin.snoc u y)`;
* for every half-open box `∏_i (a_i, b_i] × (c_i, d_i]` inside `{p : s < t_1 < ⋯ < t_{k+1}}` and
  every `F` equal to its indicator, `Φ F ∈ 𝒫₂` and `J(Φ F) = I_{k+1}(F)` (`eq:SHEchaos`). -/
theorem exists_sectionLift_snoc_walsh_eq_on_box {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J) (k : ℕ)
    (Ik : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hIk : IsMultipleWienerIntegral P W k Ik)
    (Ik1 : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hIk1 : IsMultipleWienerIntegral P W (k + 1) Ik1) :
    ∃ Φ : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)) →L[ℝ]
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
      (∀ F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)),
        ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∃ Fy : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
          ((Fy : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
            fun u => (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
          ((fun ω => (Φ F : Ω × (ℝ × ℝ) → ℝ) (ω, y)) =ᵐ[P] (Ik Fy : Ω → ℝ))) ∧
      ∀ (a b : Fin (k + 1) → ℝ × ℝ) (F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))),
        (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆
          {p | s < (p 0).1 ∧ StrictMono fun i => (p i).1} →
        (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) =ᵐ[volume]
          (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2).indicator
            (fun _ => (1 : ℝ)) →
        ∃ X : walshDomain P s G,
          (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) = Φ F ∧ J X = Ik1 F := by
  have hψ := measurePreserving_snoc k
  obtain ⟨T, hT⟩ : ∃ T : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)) →ₗᵢ[ℝ]
      Lp ℝ 2 ((volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))),
      T = Lp.compMeasurePreservingₗᵢ ℝ _ hψ := ⟨_, rfl⟩
  have hTcoe : ∀ F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ((T F : Lp ℝ 2 ((volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)))) :
        (Fin k → ℝ × ℝ) × (ℝ × ℝ) → ℝ)
        =ᵐ[(volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))]
        fun q => (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) q.1 q.2) := by
    intro F
    rw [hT]
    exact Lp.coeFn_compMeasurePreserving F hψ
  obtain ⟨Φ₀, hsec, htens⟩ := exists_sectionwise_lift (volume : Measure (Fin k → ℝ × ℝ)) P Ik
  refine ⟨Φ₀.comp T.toContinuousLinearMap, ?_, ?_⟩
  · -- The sections.
    intro F
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
      (ν := (volume : Measure (Fin k → ℝ × ℝ)))).quasiMeasurePreserving.ae (hTcoe F)
    filter_upwards [hsec (T F), Measure.ae_ae_of_ae_prod hswap] with y hy hy2
    obtain ⟨Fy, hFy, hΦ⟩ := hy
    refine ⟨Fy, ?_, hΦ⟩
    filter_upwards [hFy, hy2] with u h1 h2
    rw [h1]
    exact h2
  · -- Boxes inside the chronological set.
    intro a b F hsub hF
    by_cases hne : ∀ i, (a i).1 < (b i).1 ∧ (a i).2 < (b i).2
    swap
    · -- An empty box: `F = 0`.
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
      have hF0 : F = 0 := by
        refine Lp.ext (hF.trans ?_)
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))] with p hp
        rw [hp, hempty, Set.indicator_empty, Pi.zero_apply]
      refine ⟨0, ?_, ?_⟩
      · rw [hF0, map_zero]
        rfl
      · rw [hF0, map_zero, map_zero]
    -- A nonempty box: its corner points and the chronological order.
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
    have hAp : (volume : Measure (Fin (k + 1) → ℝ × ℝ))
        (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ≠ ⊤ := by
      rw [volume_pi_pi]
      exact ENNReal.prod_ne_top fun i _ => hRf i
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
    have hY2 : MemLp Y 2 P := (Lp.memLp _).ae_eq hIkY
    -- `Φ F` is the elementary integrand `Y 1_{R_k}`.
    have hTF : ((T F : Lp ℝ 2 ((volume : Measure (Fin k → ℝ × ℝ)).prod
        (volume : Measure (ℝ × ℝ)))) : (Fin k → ℝ × ℝ) × (ℝ × ℝ) → ℝ)
        =ᵐ[(volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))]
        fun q => ((indicatorConstLp 2 (MeasurableSet.univ_pi fun i => hR i.castSucc) hAp'
          (1 : ℝ) : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))) : (Fin k → ℝ × ℝ) → ℝ) q.1 *
          (Set.Ioc (a (Fin.last k)).1 (b (Fin.last k)).1 ×ˢ
            Set.Ioc (a (Fin.last k)).2 (b (Fin.last k)).2).indicator (fun _ => (1 : ℝ)) q.2 := by
      filter_upwards [hTcoe F, hψ.quasiMeasurePreserving.ae_eq_comp hF,
        Measure.quasiMeasurePreserving_fst.ae_eq_comp
          (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ_pi fun i => hR i.castSucc)
            (hμs := hAp') (c := (1 : ℝ)))] with q h1 h2 h3
      rw [h1]
      refine h2.trans ?_
      simp only [Function.comp_apply] at h3 ⊢
      rw [h3]
      exact indicator_pi_snoc (fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) q.1 q.2
    have hΦF : ((Φ₀.comp T.toContinuousLinearMap F : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
        : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        fun q => Y q.1 * (Set.Ioc (a (Fin.last k)).1 (b (Fin.last k)).1 ×ˢ
          Set.Ioc (a (Fin.last k)).2 (b (Fin.last k)).2).indicator (fun _ => (1 : ℝ)) q.2 := by
      filter_upwards [htens _ _ (hR (Fin.last k)) (T F) hTF,
        Measure.quasiMeasurePreserving_fst.ae_eq_comp hIkY] with q h1 h2
      simp only [Function.comp_apply] at h2
      rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, h1, h2]
    have hXmem : Φ₀.comp T.toContinuousLinearMap F ∈ walshDomain P s G :=
      mem_walshDomain_of_ae_eq P s G _ (a (Fin.last k)).1 (b (Fin.last k)).1 has
        (Set.Ioc (a (Fin.last k)).2 (b (Fin.last k)).2) Y (hR (Fin.last k)) (hRf (Fin.last k))
        (hne (Fin.last k)).1 hYG hY2 hΦF
    refine ⟨⟨_, hXmem⟩, rfl, ?_⟩
    -- The Walsh integral is the `(k + 1)`-fold integral.
    have hJX := hJ ⟨_, hXmem⟩ (a (Fin.last k)).1 (b (Fin.last k)).1 has
      (Set.Ioc (a (Fin.last k)).2 (b (Fin.last k)).2) Y (hR (Fin.last k)) (hRf (Fin.last k))
      (hne (Fin.last k)).1 hYG hY2 hΦF
    have hFeq : F = indicatorConstLp 2 (MeasurableSet.univ_pi hR) hAp (1 : ℝ) :=
      Lp.ext (hF.trans indicatorConstLp_coeFn.symm)
    have hIk1box := hIk1 (fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) hR hRf
      hAp hdisj
    rw [show Ik1 F = Ik1 (indicatorConstLp 2 (MeasurableSet.univ_pi hR) hAp (1 : ℝ)) from
      congrArg Ik1 hFeq]
    refine Lp.ext ?_
    filter_upwards [hJX, hIk1box] with ω h1 h2
    rw [h1, h2, Fin.prod_univ_castSucc, hY]

end GreensCDRP

end
