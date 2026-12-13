module

public import KPZErgodicity.Main.Busemann.GreenBridgeRetained
public import KPZErgodicity.Main.Busemann.GreenBridgeIntegral

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- The physical band mixture converges to the outer-ray limit, which agrees with
 the full-source limit. This is step 3 of the source-time plan
 (`green-shift-mixture-limit`), using `green_band_mixture_integral_comparison`,
 `green_bridge_profile_integrable`, and `green_band_mixture_retained_identity`. -/
theorem green_shift_mixture_limit
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt *
          AppendixC.green g r v d u hrd)
    (s x t y e : ℝ) (hst : s < t) (hte : t < e) (hes : e < s + 1)
    (a d v lo hi : ℕ → ℝ) (had : ∀ j, a j < d j)
    (hds : ∀ j, d j < s) (hband : ∀ j, lo j < hi j) (α β : ℝ) :
    let P := fun j z u => AppendixC.green g (d j) z s u (hds j) /
      AppendixC.green g (d j) z s x (hds j)
    let B := fun j u => ∫ z in Set.Ioo (lo j) (hi j),
      AppendixC.green g (a j) (v j) (d j) z (had j) *
        AppendixC.green g (d j) z s u (hds j)
    let Ds := fun j => AppendixC.green g (a j) (v j) s x ((had j).trans (hds j))
    let Dt := fun j => AppendixC.green g (a j) (v j) t y ((had j).trans ((hds j).trans hst))
    let Os := fun j => ∫ z in (Set.Ioo (lo j) (hi j))ᶜ,
      AppendixC.green g (d j) z s x (hds j) * AppendixC.green g (a j) (v j) (d j) z (had j)
    let Ot := fun j => ∫ z in (Set.Ioo (lo j) (hi j))ᶜ,
      AppendixC.green g (d j) z t y ((hds j).trans hst) * AppendixC.green g (a j) (v j) (d j) z (had j)
    Tendsto (fun j => Os j / Ds j) atTop (𝓝 0) →
    Tendsto (fun j => Ot j / Dt j) atTop (𝓝 0) →
    Tendsto (fun j => Dt j / Ds j) atTop (𝓝 (Real.exp α)) →
    Tendsto (fun j => AppendixC.green g (d j) (lo j) t y ((hds j).trans hst) /
      AppendixC.green g (d j) (lo j) s x (hds j)) atTop (𝓝 (Real.exp β)) →
    Tendsto (fun j => AppendixC.green g (d j) (hi j) t y ((hds j).trans hst) /
      AppendixC.green g (d j) (hi j) s x (hds j)) atTop (𝓝 (Real.exp β)) →
    (∃ c₁ c₂ : ℝ,
      Tendsto (fun j => AppendixC.green g (d j) (lo j) e 0 ((hds j).trans (hst.trans hte)) /
        AppendixC.green g (d j) (lo j) s x (hds j)) atTop (𝓝 c₁) ∧
      Tendsto (fun j => AppendixC.green g (d j) (hi j) e 0 ((hds j).trans (hst.trans hte)) /
        AppendixC.green g (d j) (hi j) s x (hds j)) atTop (𝓝 c₂)) →
    (∀ R : ℕ, 1 ≤ R → ∀ u ∈ ({-(R : ℝ), (R : ℝ)} : Set ℝ),
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun j => P j (lo j) u) atTop (𝓝 c) ∧
        Tendsto (fun j => P j (hi j) u) atTop (𝓝 c)) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 1 ≤ R ∧ ∀ u ∉ Set.Icc (-(R : ℝ)) (R : ℝ),
      AppendixC.green g s u t y hst / AppendixC.green g s u e 0 (hst.trans hte) ≤ ε) →
    (∀ j, Integrable (fun u => AppendixC.green g s u t y hst * (B j u / B j x))) ∧
    Tendsto (fun j => ∫ u, AppendixC.green g s u t y hst * (B j u / B j x)) atTop (𝓝 (Real.exp β)) ∧
    Real.exp α = Real.exp β ∧ α = β := by
  intro P B Ds Dt Os Ot hos hot hdt hlo hhi hmass hend htail
  -- The common positive endpoint limits imply relative errors vanish.
  have he (R : ℕ) (hR : 1 ≤ R) (u : ℝ) (hu : u ∈ ({-(R : ℝ), (R : ℝ)} : Set ℝ)) :
      Tendsto (fun j => P j (hi j) u / P j (lo j) u) atTop (𝓝 1) := by
    obtain ⟨c, hc, hl, hh⟩ := hend R hR u hu
    have h := hh.div hl (ne_of_gt hc)
    change Tendsto (fun j => P j (hi j) u / P j (lo j) u) atTop (𝓝 (c / c)) at h
    simpa only [div_self (ne_of_gt hc)] using h
  have hend' : ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun j => P j (hi j) (-(R : ℝ)) / P j (lo j) (-(R : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun j => P j (hi j) (R : ℝ) / P j (lo j) (R : ℝ)) atTop (𝓝 1) := by
    intro R hR
    exact ⟨he R hR _ (by simp), he R hR _ (by simp)⟩
  -- CK identifies later-kernel masses with the two finite ray ratios.
  obtain ⟨c₁, c₂, hc₁, hc₂⟩ := hmass
  have hm₁ : Tendsto (fun j => ∫ u, AppendixC.green g s u e 0 (hst.trans hte) * P j (lo j) u) atTop (𝓝 c₁) := by
    convert hc₁ using 1
    funext j
    exact (green_bridge_profile_integrable g hg hck (d j) (lo j) s x e 0 (hds j) (hst.trans hte)).2.2
  have hm₂ : Tendsto (fun j => ∫ u, AppendixC.green g s u e 0 (hst.trans hte) * P j (hi j) u) atTop (𝓝 c₂) := by
    convert hc₂ using 1
    funext j
    exact (green_bridge_profile_integrable g hg hck (d j) (hi j) s x e 0 (hds j) (hst.trans hte)).2.2
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
      (∫ u, AppendixC.green g s u e 0 (hst.trans hte) * P j (lo j) u) ≤ C ∧
      (∫ u, AppendixC.green g s u e 0 (hst.trans hte) * P j (hi j) u) ≤ C := by
    refine ⟨max (max (c₁ + 1) (c₂ + 1)) 0, le_max_right _ _, ?_⟩
    filter_upwards [(tendsto_order.1 hm₁).2 (c₁ + 1) (by linarith),
      (tendsto_order.1 hm₂).2 (c₂ + 1) (by linarith)] with j h₁ h₂
    exact ⟨h₁.le.trans ((le_max_left _ _).trans (le_max_left _ _)),
      h₂.le.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hc := green_band_mixture_integral_comparison g hg hck s x t y e hst hte hes
    a d v lo hi had hds hband hend' hbound htail
  -- The lower profile has the prescribed ray limit.
  have hl : Tendsto (fun j => ∫ u, AppendixC.green g s u t y hst * P j (lo j) u)
      atTop (𝓝 (Real.exp β)) := by
    convert hlo using 1
    funext j
    exact (green_bridge_profile_integrable g hg hck (d j) (lo j) s x t y (hds j) hst).2.2
  have hm : Tendsto (fun j => ∫ u, AppendixC.green g s u t y hst * (B j u / B j x))
      atTop (𝓝 (Real.exp β)) := by
    have h := hc.2.2.add hl
    dsimp only [P, B] at h ⊢
    simpa only [sub_add_cancel, zero_add] using h
  -- The retained fractions tend to one; their ratio identifies the full limit.
  have hf : Tendsto (fun j => (1 - Ot j / Dt j) / (1 - Os j / Ds j)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hot).div ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hos) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    change Tendsto (fun j => (1 - Ot j / Dt j) / (1 - Os j / Ds j)) atTop (𝓝 ((1 - 0) / (1 - 0))) at h
    simpa using h
  have hm' : Tendsto (fun j => ∫ u, AppendixC.green g s u t y hst * (B j u / B j x))
      atTop (𝓝 (Real.exp α)) := by
    have h := hdt.mul hf
    simp only [mul_one] at h
    convert h using 1
    funext j
    have hr := green_band_mixture_retained_identity g hg hck (a j) (d j) s t (v j)
      (lo j) (hi j) x y (had j) (hds j) hst (hband j)
    exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hexp : Real.exp α = Real.exp β := tendsto_nhds_unique hm' hm
  exact ⟨fun j => (hc.1 j).1, hm, hexp, Real.exp_injective hexp⟩

end KPZErgodicity
