module

public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
import GreensCDRP.Walsh.Defs
import GreensCDRP.Noise.SigmaBasic
import Mathlib.MeasureTheory.Function.Holder

/-! H32: restriction and locality of the Walsh integral for the compatible past filtration
`t ↦ 𝓕^W_{s,t}` used from the intermediate time `r` (audit HRa, Run 105: the supported-integrand
export is replaced by the cut export, which is what the restarted mild equation needs). -/
public section
namespace GreensCDRP
open MeasureTheory
universe u

/-- Multiplication by the indicator of `{time > r}` is a continuous linear map on
`L²(ℙ ⊗ dr dz)`. -/
private theorem exists_cut_continuousLinearMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℝ) :
    ∃ M : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))) →L[ℝ]
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
      ∀ X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
        ((M X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        fun q => (Set.Ioi r).indicator (fun _ => (1 : ℝ)) q.2.1 *
          (X : Ω × (ℝ × ℝ) → ℝ) q := by
  set g : Ω × (ℝ × ℝ) → ℝ := fun q => (Set.Ioi r).indicator (fun _ => (1 : ℝ)) q.2.1 with hg
  have hgm : Measurable g :=
    (measurable_const.indicator measurableSet_Ioi).comp (measurable_fst.comp measurable_snd)
  have hgb : MemLp g ⊤ (P.prod (volume : Measure (ℝ × ℝ))) :=
    memLp_top_of_bound hgm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => by
      by_cases h : q.2.1 ∈ Set.Ioi r
      · simp [hg, Set.indicator_of_mem h]
      · simp [hg, Set.indicator_of_notMem h])
  refine ⟨(ContinuousLinearMap.mul ℝ ℝ).holderL (P.prod (volume : Measure (ℝ × ℝ))) ⊤ 2 2
    (hgb.toLp g), fun X => ?_⟩
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hgb.toLp g) X,
    hgb.coeFn_toLp] with q h1 h2
  rw [ContinuousLinearMap.holderL_apply_apply, h1, ContinuousLinearMap.mul_apply', h2]

/-- `1_{(r,∞)}(v) 1_{(a,b] × B}(v,w) = 1_{(max a r, b] × B}(v,w)`. -/
private theorem indicator_Ioi_mul_indicator_Ioc_prod (r a b : ℝ) (B : Set ℝ) (p : ℝ × ℝ) :
    (Set.Ioi r).indicator (fun _ => (1 : ℝ)) p.1 *
        (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p =
      (Set.Ioc (max a r) b ×ˢ B).indicator (fun _ => (1 : ℝ)) p := by
  classical
  obtain ⟨v, w⟩ := p
  simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_prod, Set.mem_Ioc, max_lt_iff]
  split_ifs <;> first | (exfalso; tauto) | norm_num

/-- Cutting at `r`: the cut of an integrand from `s` is an integrand from `r` for the
restarted filtration. -/
private theorem cut_mem_walshDomain_restart {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s r : ℝ) (hsr : s ≤ r)
    (M : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))) →L[ℝ]
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hM : ∀ X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
        ((M X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        fun q => (Set.Ioi r).indicator (fun _ => (1 : ℝ)) q.2.1 *
          (X : Ω × (ℝ × ℝ) → ℝ) q)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hX : X ∈ walshDomain P s (noiseFiltration P W s)) :
    M X ∈ walshDomain P r (fun t ht => noiseFiltration P W s t (hsr.trans ht)) := by
  have hle : walshDomain P s (noiseFiltration P W s) ≤
      (walshDomain P r (fun t ht => noiseFiltration P W s t (hsr.trans ht))).comap
        (M : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))) →ₗ[ℝ]
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := by
    refine walshDomain_le_of_isClosed P s _ _
      ((isClosed_walshDomain P r _).preimage M.continuous) ?_
    rintro e ⟨a, b, hsa, B, Y, hab, hB, hBf, hYG, hY, he⟩
    show M e ∈ walshDomain P r (fun t ht => noiseFiltration P W s t (hsr.trans ht))
    by_cases hc : max a r < b
    · refine mem_walshDomain_of_ae_eq P r _ (M e) (max a r) b (le_max_right a r) B Y
        (measurableSet_Ioc.prod hB) (volume_Ioc_prod_ne_top _ _ hBf) hc
        (hYG.mono (noiseFiltration_mono P W s a (max a r) hsa (le_max_left a r)) le_rfl) hY ?_
      filter_upwards [hM e, he] with q h1 h2
      rw [h1, h2, ← indicator_Ioi_mul_indicator_Ioc_prod r a b B q.2]
      ring
    · have h0 : M e = 0 := by
        refine Lp.ext ?_
        filter_upwards [hM e, he, Lp.coeFn_zero ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))]
          with q h1 h2 h3
        rw [h1, h2, h3, mul_left_comm, indicator_Ioi_mul_indicator_Ioc_prod r a b B q.2,
          Set.Ioc_eq_empty hc, Set.empty_prod, Set.indicator_empty, mul_zero, Pi.zero_apply]
      exact h0 ▸ Submodule.zero_mem _
  exact hle hX

/-- Every integrand from `r` for the restarted filtration `t ↦ 𝓕^W_{s,t}` is an integrand
from `s` for `𝓕^W_{s,·}`. -/
theorem walshDomain_noiseFiltration_restart_le
    (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (s r : ℝ) (hsr : s ≤ r) :
    walshDomain P r (fun t ht => noiseFiltration P W s t (hsr.trans ht)) ≤
      walshDomain P s (noiseFiltration P W s) := by
  refine walshDomain_le_of_isClosed P r _ _ (isClosed_walshDomain P s _) ?_
  rintro X ⟨a, b, hra, B, Y, hab, hB, hBf, hYG, hY, hX⟩
  exact walshElementarySet_subset_walshDomain P s _
    ⟨a, b, hsr.trans hra, B, Y, hab, hB, hBf, hYG, hY, hX⟩

/-- The cut `1_{(r,∞)}(time) X` of an integrand `X` from `s` is an integrand from `r` for the
restarted filtration `t ↦ 𝓕^W_{s,t}`. -/
theorem exists_walshDomain_restart_cut
    (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (s r : ℝ) (hsr : s ≤ r)
    (X : walshDomain P s (noiseFiltration P W s)) :
    ∃ Y : walshDomain P r (fun t ht => noiseFiltration P W s t (hsr.trans ht)),
      ((Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      fun q => (Set.Ioi r).indicator (fun _ => (1 : ℝ)) q.2.1 *
        ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) q := by
  obtain ⟨M, hM⟩ := exists_cut_continuousLinearMap P r
  exact ⟨⟨M X, cut_mem_walshDomain_restart P W s r hsr M hM X X.2⟩, hM X⟩

/-- The Walsh integral from `s` restricts to a Walsh integral from `r` for the restarted
filtration, with the same value on every common integrand. -/
theorem exists_isWalshIntegral_restart_eq
    (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (s r : ℝ) (hsr : s ≤ r)
    (J : walshDomain P s (noiseFiltration P W s) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W s (noiseFiltration P W s) J) :
    ∃ Jr : walshDomain P r
      (fun t ht => noiseFiltration P W s t (hsr.trans ht)) →ₗᵢ[ℝ] Lp ℝ 2 P,
      IsWalshIntegral P W r
        (fun t ht => noiseFiltration P W s t (hsr.trans ht)) Jr ∧
      ∀ (X : walshDomain P s (noiseFiltration P W s))
        (Y : walshDomain P r (fun t ht => noiseFiltration P W s t (hsr.trans ht))),
        (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) = Y →
          J X = Jr Y := by
  have hle := walshDomain_noiseFiltration_restart_le Ω P W s r hsr
  let ι : walshDomain P r (fun t ht => noiseFiltration P W s t (hsr.trans ht)) →ₗᵢ[ℝ]
      walshDomain P s (noiseFiltration P W s) :=
    { toLinearMap := Submodule.inclusion hle
      norm_map' := fun _ => rfl }
  refine ⟨J.comp ι, ?_, ?_⟩
  · intro X a b har B Y hR hRf hab hYG hY hX
    exact hJ (ι X) a b (hsr.trans har) B Y hR hRf hab hYG hY hX
  · intro X Y hXY
    have hι : ι Y = X := Subtype.ext hXY.symm
    simp only [LinearIsometry.coe_comp, Function.comp_apply, hι]

end GreensCDRP
end
