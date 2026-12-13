module

public import KPZHorizon.HorizonExistence
public import KPZHorizon.HorizonReflection.Profiles
public import PathLaws.Cadlag.PathsAux

@[expose] public section

/-! # Continuity of the horizon at a fixed deterministic drift

H `itm:reflinv`, with KH-E23: the two Brownian profile laws and increment
order identify the left and ordinary profiles at each fixed drift. Finite
families share a full-measure event; no event for all real drifts is asserted.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

private theorem measurable_horizon_left_profile (l : ℝ) :
    Measurable (fun F : HorizonPath => horizonLeftProfile F l) := by
  -- A fixed sequence approaches the drift strictly from below.
  let a : ℕ → ℝ := fun n => l - 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝[<] l) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [a, sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Eventually.of_forall fun n => by
        change l - 1 / ((n : ℝ) + 1) < l
        exact sub_lt_self l (by positivity)
  -- Coordinate maps are measurable, and their profile limits are the left profiles.
  apply measurable_of_tendsto_metrizable
    (f := fun n (F : HorizonPath) => F.1 (a n))
    (fun n => (measurable_pi_apply (a n)).comp
      (comap_measurable (fun F : HorizonPath => F.1)))
  exact tendsto_pi_nhds.mpr fun F => (F.2.tendsto_nhdsLT_leftLim l).comp ha

private theorem horizon_left_profile_bounds (F : HorizonPath)
    (hpin : PathLaws.Cadlag.pinned_profiles F.1)
    (hmono : PathLaws.Cadlag.monotone_increments F.1) (l : ℝ) :
    horizonLeftProfile F l 0 = 0 ∧
      PathLaws.Cadlag.increment_le (horizonLeftProfile F l) (F.1 l) := by
  have hleft := F.2.tendsto_nhdsLT_leftLim l
  -- Evaluation at zero passes pinning to the left limit.
  have hzero (a : ℝ) : F.1 a 0 = 0 := hpin a
  have hz : Tendsto (fun a : ℝ => F.1 a 0) (𝓝[<] l) (𝓝 0) := by
    simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] l) (𝓝 0))
  refine ⟨tendsto_nhds_unique
    (((continuous_eval_const 0).tendsto _).comp hleft) hz, ?_⟩
  -- Every increment below the drift is bounded by the increment at that drift.
  intro x y hxy
  apply le_of_tendsto
    ((((continuous_eval_const y).tendsto _).comp hleft).sub
      (((continuous_eval_const x).tendsto _).comp hleft))
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact hmono a l ha.le x y hxy

/-- H `itm:reflinv`, KH-E23: at each deterministic drift, the left and
ordinary horizon profiles agree almost surely under the given horizon law. -/
theorem horizon_left_profile_ae_eq (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) (l : ℝ) :
    (fun F => horizonLeftProfile F l) =ᵐ[μ] (fun F => F.1 l) := by
  -- Realize the given law by the pinned, increment-ordered rational extension.
  obtain ⟨Q, hQ, _⟩ := rational_horizon_law_exists_unique_provider β
  obtain ⟨ext, QS, mext, hext, _, hmap, _, hbrownian⟩ :=
    rational_horizon_construction_provider β Q hQ μ hμ
  let L := fun f => horizonLeftProfile (ext f) l
  let R := fun f => (ext f).1 l
  -- Both profiles have the Brownian law at this real drift.
  have hid := PathLaws.identDistrib_two_sided_brownian_with_drift_provider
    (QS : Measure _) (QS : Measure _) L R 1 l (hbrownian l).2 (hbrownian l).1
  -- Pinning and increment order follow from the extension's left limit.
  have heq : L =ᵐ[(QS : Measure _)] R :=
    PathLaws.Cadlag.ae_eq_of_increment_le_of_map_eq_provider (QS : Measure _) L R
      hid.aemeasurable_fst hid.aemeasurable_snd
      (Eventually.of_forall fun f =>
        ⟨(horizon_left_profile_bounds (ext f) (hext f).2.1 (hext f).2.2 l).1,
          (hext f).2.1 l⟩)
      (Eventually.of_forall fun f =>
        (horizon_left_profile_bounds (ext f) (hext f).2.1 (hext f).2.2 l).2)
      hid.map_eq
  -- Measurability of the equality event permits transfer to the arbitrary given law.
  have hm : MeasurableSet {F : HorizonPath | horizonLeftProfile F l = F.1 l} :=
    measurableSet_eq_fun (measurable_horizon_left_profile l)
      ((measurable_pi_apply l).comp (comap_measurable (fun F : HorizonPath => F.1)))
  rw [← hmap]
  exact (ae_map_iff mext.aemeasurable hm).mpr heq

/-- H `itm:reflinv`, KH-E23: a horizon path is continuous in the profile
topology at each fixed deterministic drift, almost surely. -/
theorem horizon_continuousAt_ae (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) (l : ℝ) :
    ∀ᵐ F ∂μ, ContinuousAt F.1 l := by
  filter_upwards [horizon_left_profile_ae_eq β μ hμ l] with F hF
  -- The identified left limit and càdlàg right continuity give continuity.
  apply continuousAt_iff_continuous_left'_right'.mpr
  have hl := F.2.tendsto_nhdsLT_leftLim l
  change Tendsto F.1 (𝓝[<] l) (𝓝 (horizonLeftProfile F l)) at hl
  rw [hF] at hl
  exact ⟨hl, F.2.isRightContinuous l⟩

/-- H `itm:reflinv`, KH-E23: at a fixed deterministic drift, the reflected
family agrees almost surely with the spatial reflection at the opposite drift. -/
theorem horizon_reflected_family_ae_eq (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) (l : ℝ) :
    (fun F => horizonReflectedFamily F l) =ᵐ[μ]
      (fun F => (F.1 (-l)).comp ⟨fun x : ℝ => -x, continuous_neg⟩) := by
  filter_upwards [horizon_left_profile_ae_eq β μ hμ (-l)] with F hF
  -- Substitute the ordinary profile into the definition of the reflected family.
  change (horizonLeftProfile F (-l)).comp ⟨fun x : ℝ => -x, continuous_neg⟩ = _
  rw [hF]

/-- H `itm:reflinv`, KH-E23: any finite indexed family of deterministic
drifts has simultaneous agreement of its left and ordinary profiles. -/
theorem horizon_left_profile_ae_eq_finite {ι : Type*} [Finite ι]
    (β : PositiveTemperature) (μ : Measure HorizonPath)
    (hμ : is_kpz_horizon_law β μ) (l : ι → ℝ) :
    ∀ᵐ F ∂μ, ∀ i, horizonLeftProfile F (l i) = F.1 (l i) := by
  exact ae_all_iff.mpr fun i => horizon_left_profile_ae_eq β μ hμ (l i)

/-- H `itm:reflinv`, KH-E23: horizon paths are almost surely continuous
at every drift of an arbitrary finite indexed deterministic family. -/
theorem horizon_continuousAt_ae_finite {ι : Type*} [Finite ι]
    (β : PositiveTemperature) (μ : Measure HorizonPath)
    (hμ : is_kpz_horizon_law β μ) (l : ι → ℝ) :
    ∀ᵐ F ∂μ, ∀ i, ContinuousAt F.1 (l i) := by
  exact ae_all_iff.mpr fun i => horizon_continuousAt_ae β μ hμ (l i)

/-- H `itm:reflinv`, KH-E23: a finite indexed deterministic drift family
has the reflected profile formula on one full-measure event, with its indices retained. -/
theorem horizon_reflected_family_ae_eq_finite {ι : Type*} [Finite ι]
    (β : PositiveTemperature) (μ : Measure HorizonPath)
    (hμ : is_kpz_horizon_law β μ) (l : ι → ℝ) :
    ∀ᵐ F ∂μ, ∀ i, horizonReflectedFamily F (l i) =
      (F.1 (-l i)).comp ⟨fun x : ℝ => -x, continuous_neg⟩ := by
  exact ae_all_iff.mpr fun i => horizon_reflected_family_ae_eq β μ hμ (l i)

end KPZHorizon
