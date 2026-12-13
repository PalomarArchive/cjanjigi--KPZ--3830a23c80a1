module

public import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity
public import KPZErgodicity.Main.Provider.SameTimeBounds.GreenCrossing

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

-- Compare the two point-source ratios on the rational endpoint grid.
private theorem rational_spatial_slope_order
    {z : GreensCDRP.NormalizedGreenFunction} {b : SignedCocycle}
    (hc : ∀ x y : ℝ, x < y → ∀ s t : ℝ, s < t → ∀ v w : ℝ, v < w →
      ∃ qv qw : ℝ, is_point_source_ratio z s v t x t y qv ∧
        is_point_source_ratio z s w t x t y qw ∧ qv < qw)
    (hr : ∀ a : ℚ, is_dense_green_ratio_limit z a (b (a : ℝ) .minus))
    (a c t x y : ℚ) (hac : a < c) (hxy : x < y) :
    b (a : ℝ) .minus (((t : ℝ), (x : ℝ)), ((t : ℝ), (y : ℝ))) ≤
      b (c : ℝ) .minus (((t : ℝ), (x : ℝ)), ((t : ℝ), (y : ℝ))) := by
  obtain ⟨u, hu, htu⟩ := hr a ((t,x),(t,y))
  obtain ⟨v, hv, htv⟩ := hr c ((t,x),(t,y))
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (-(t : ℝ))
  have hord : ∀ᶠ n : ℕ in atTop, u n ≤ v n := by
    filter_upwards [hu, hv, eventually_ge_atTop N] with n hun hvn hn
    have ht : -((n : ℝ) + 1) < (t : ℝ) := by
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hs : (a : ℝ) * ((n : ℝ) + 1) < (c : ℝ) * ((n : ℝ) + 1) := by
      apply mul_lt_mul_of_pos_right (by exact_mod_cast hac)
      positivity
    obtain ⟨q₁, q₂, hq₁, hq₂, hq⟩ := hc (x : ℝ) (y : ℝ)
      (by exact_mod_cast hxy) _ _ ht _ _ hs
    obtain ⟨_, _, _, hu'⟩ := hun
    obtain ⟨_, _, _, hv'⟩ := hvn
    obtain ⟨_, _, _, hq₁'⟩ := hq₁
    obtain ⟨_, _, _, hq₂'⟩ := hq₂
    rw [hq₁', hq₂'] at hq
    rw [hu', hv']
    exact hq.le
  apply Real.exp_le_exp.mp
  exact le_of_tendsto_of_tendsto htu htv hord

-- Continuity extends the rational endpoint comparison while preserving spatial order.
private theorem spatial_slope_order
    {z : GreensCDRP.NormalizedGreenFunction} {b : SignedCocycle}
    (hc : ∀ x y : ℝ, x < y → ∀ s t : ℝ, s < t → ∀ v w : ℝ, v < w →
      ∃ qv qw : ℝ, is_point_source_ratio z s v t x t y qv ∧
        is_point_source_ratio z s w t x t y qw ∧ qv < qw)
    (hr : ∀ a : ℚ, is_dense_green_ratio_limit z a (b (a : ℝ) .minus))
    (a c : ℚ) (hac : a < c) (t x y : ℝ) (hxy : x < y) :
    b (a : ℝ) .minus ((t,x),(t,y)) ≤ b (c : ℝ) .minus ((t,x),(t,y)) := by
  obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
  obtain ⟨v, _, _, hv⟩ := Real.exists_seq_rat_strictMono_tendsto x
  obtain ⟨w, _, _, hw⟩ := Real.exists_seq_rat_strictMono_tendsto y
  have hq : Tendsto (fun n => (((u n : ℝ), (v n : ℝ)), ((u n : ℝ), (w n : ℝ))))
      atTop (𝓝 ((t,x),(t,y))) := (hu.prodMk_nhds hv).prodMk_nhds (hu.prodMk_nhds hw)
  have ha := ((b (a : ℝ) .minus).continuous.tendsto _).comp hq
  have hb := ((b (c : ℝ) .minus).continuous.tendsto _).comp hq
  apply le_of_tendsto_of_tendsto ha hb
  filter_upwards [hv.eventually_lt_const (show x < (x+y)/2 by linarith),
    hw.eventually_const_lt (show (x+y)/2 < y by linarith)] with n hvn hwn
  apply rational_spatial_slope_order hc hr a c (u n) (v n) (w n) hac
  exact_mod_cast hvn.trans hwn

-- One-sided rational limits transfer the rational-slope order to signed slopes.
private theorem signed_forward_order
    {z : GreensCDRP.NormalizedGreenFunction} {b : SignedCocycle}
    (hc : ∀ x y : ℝ, x < y → ∀ s t : ℝ, s < t → ∀ v w : ℝ, v < w →
      ∃ qv qw : ℝ, is_point_source_ratio z s v t x t y qv ∧
        is_point_source_ratio z s w t x t y qw ∧ qv < qw)
    (hr : ∀ a : ℚ, is_dense_green_ratio_limit z a (b (a : ℝ) .minus))
    (hl : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes (fun mu => b mu.1 .minus) lam sig q (b lam sig q))
    (t x y mu lam : ℝ) (hxy : x < y) (hm : mu < lam) :
    b mu .minus ((t,x),(t,y)) ≤ b mu .plus ((t,x),(t,y)) ∧
    b mu .plus ((t,x),(t,y)) ≤ b lam .minus ((t,x),(t,y)) ∧
    b lam .minus ((t,x),(t,y)) ≤ b lam .plus ((t,x),(t,y)) := by
  obtain ⟨a, _, ha, hta⟩ := Real.exists_seq_rat_strictMono_tendsto mu
  obtain ⟨c, _, hc', htc⟩ := Real.exists_seq_rat_strictAnti_tendsto mu
  obtain ⟨d, _, hd, htd⟩ := Real.exists_seq_rat_strictMono_tendsto lam
  obtain ⟨e, _, he, hte⟩ := Real.exists_seq_rat_strictAnti_tendsto lam
  let lift (u : ℕ → ℚ) : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
    fun n => ⟨(u n : ℝ), ⟨u n, rfl⟩⟩
  have hla : Tendsto (lift a) atTop (comap (fun p : DenseSlopeIndex rationalBusemannSlopes => (p : ℝ)) (𝓝[<] mu)) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨hta, Eventually.of_forall ha⟩)
  have hlc : Tendsto (lift c) atTop (comap (fun p : DenseSlopeIndex rationalBusemannSlopes => (p : ℝ)) (𝓝[>] mu)) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨htc, Eventually.of_forall hc'⟩)
  have hld : Tendsto (lift d) atTop (comap (fun p : DenseSlopeIndex rationalBusemannSlopes => (p : ℝ)) (𝓝[<] lam)) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨htd, Eventually.of_forall hd⟩)
  have hle : Tendsto (lift e) atTop (comap (fun p : DenseSlopeIndex rationalBusemannSlopes => (p : ℝ)) (𝓝[>] lam)) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨hte, Eventually.of_forall he⟩)
  have hta' := (hl mu .minus ((t,x),(t,y))).comp hla
  have htc' := (hl mu .plus ((t,x),(t,y))).comp hlc
  have htd' := (hl lam .minus ((t,x),(t,y))).comp hld
  have hte' := (hl lam .plus ((t,x),(t,y))).comp hle
  refine ⟨le_of_tendsto_of_tendsto hta' htc' ?_,
    le_of_tendsto_of_tendsto htc' htd' ?_, le_of_tendsto_of_tendsto htd' hte' ?_⟩
  · exact Eventually.of_forall fun n => spatial_slope_order hc hr _ _
      (by exact_mod_cast (ha n).trans (hc' n)) t x y hxy
  · filter_upwards [htc.eventually_lt_const (show mu < (mu+lam)/2 by linarith),
      htd.eventually_const_lt (show (mu+lam)/2 < lam by linarith)] with n hn hn'
    exact spatial_slope_order hc hr _ _ (by exact_mod_cast hn.trans hn') t x y hxy
  · exact Eventually.of_forall fun n => spatial_slope_order hc hr _ _
      (by exact_mod_cast (hd n).trans (he n)) t x y hxy

/-- `original-signed-spatial-slope-monotonicity`: the reconstruction limits in
`is_original_noise_busemann`, the crossing event of `green_crossing_provider`, and
`original_noise_busemann_additivity` give all six signed spatial inequalities. -/
theorem original_noise_busemann_spatial_slope_monotonicity
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∀ t x y mu lam : ℝ, x < y → mu < lam →
        B ω mu .minus ((t,x),(t,y)) ≤ B ω mu .plus ((t,x),(t,y)) ∧
        B ω mu .plus ((t,x),(t,y)) ≤ B ω lam .minus ((t,x),(t,y)) ∧
        B ω lam .minus ((t,x),(t,y)) ≤ B ω lam .plus ((t,x),(t,y)) ∧
        B ω mu .plus ((t,y),(t,x)) ≤ B ω mu .minus ((t,y),(t,x)) ∧
        B ω lam .minus ((t,y),(t,x)) ≤ B ω mu .plus ((t,y),(t,x)) ∧
        B ω lam .plus ((t,y),(t,x)) ≤ B ω lam .minus ((t,y),(t,x)) := by
  obtain ⟨E, hEm, hE, hcross⟩ := green_crossing_provider P W hW Z hZ
  -- Completion preserves the mass of the measurable crossing event.
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, ω ∈ E := by
    apply ae_iff.mpr
    change P.completion Eᶜ = 0
    calc
      P.completion Eᶜ = P Eᶜ := Measure.completion_apply P Eᶜ
      _ = 0 := (prob_compl_eq_zero_iff hEm).mpr hE
  filter_upwards [hEae, hB.2.2.2, original_noise_busemann_additivity P W Z B hB] with ω hω hr ha
  intro t x y mu lam hxy hm
  have hf := signed_forward_order (hcross ω hω) hr.1 hr.2 t x y mu lam hxy hm
  -- Additivity at coincident endpoints makes each reverse increment its negative.
  have hrev (s : ℝ) (sig : BusemannSign) :
      B ω s sig ((t,y),(t,x)) = -B ω s sig ((t,x),(t,y)) := by
    have hz := ha s sig t x t x t x
    have hzero : B ω s sig ((t,x),(t,x)) = 0 := by linarith
    have h := ha s sig t x t y t x
    linarith
  refine ⟨hf.1, hf.2.1, hf.2.2, ?_, ?_, ?_⟩
  · rw [hrev, hrev]; linarith [hf.1]
  · rw [hrev, hrev]; linarith [hf.2.1]
  · rw [hrev, hrev]; linarith [hf.2.2]

end KPZErgodicity
end
