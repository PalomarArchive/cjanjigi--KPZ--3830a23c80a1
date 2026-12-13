module

public import ErgodicTheory.ContinuousMean
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Continuous flow averages, invariant functions, and the correlation criterion of `dz-erg100`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

noncomputable section

namespace ErgodicTheory

variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The pullback operators used in the Hilbert-space argument for `dz-erg100`. -/
def flowPullback (Q : Measure Y) (θ : ℝ → Y → Y)
    (hpres : ∀ t, MeasurePreserving (θ t) Q Q) (t : ℝ≥0) :
    Lp ℝ 2 Q →L[ℝ] Lp ℝ 2 Q :=
  (Lp.compMeasurePreservingₗᵢ ℝ (θ t) (hpres t)).toContinuousLinearMap

/-- The pullback operators form a strongly continuous contraction semigroup,
as required for the mean theorem in `dz-erg100`. -/
theorem flowPullback_semigroup (Q : Measure Y) [IsProbabilityMeasure Q]
    (θ : ℝ → Y → Y) (hc : Continuous (fun q : ℝ × Y => θ q.1 q.2))
    (h0 : ∀ y, θ 0 y = y) (hadd : ∀ s t y, θ (s + t) y = θ s (θ t y))
    (hpres : ∀ t, MeasurePreserving (θ t) Q Q) :
    flowPullback Q θ hpres 0 = 1 ∧
    (∀ s t, flowPullback Q θ hpres (s + t) =
      (flowPullback Q θ hpres t).comp (flowPullback Q θ hpres s)) ∧
    (∀ t, ‖flowPullback Q θ hpres t‖ ≤ 1) ∧
    (∀ v, Continuous (fun t => flowPullback Q θ hpres t v)) := by
  have hcoe (t : ℝ≥0) (v : Lp ℝ 2 Q) :
      flowPullback Q θ hpres t v =ᵐ[Q] fun y => v (θ t y) :=
    Lp.coeFn_compMeasurePreserving v (hpres t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    filter_upwards [hcoe 0 v] with y hy
    simpa only [NNReal.coe_zero, h0, one_apply_eq_self] using hy
  · intro s t
    ext v
    filter_upwards [hcoe (s + t) v, hcoe t (flowPullback Q θ hpres s v),
      (hpres t).quasiMeasurePreserving.ae (hcoe s v)] with y hy hz hw
    simpa only [ContinuousLinearMap.comp_apply, NNReal.coe_add, hadd] using
      (hy.trans (by rw [NNReal.coe_add, hadd])).trans (hz.trans hw).symm
  · intro t
    refine (flowPullback Q θ hpres t).opNorm_le_bound zero_le_one ?_
    intro v
    exact le_of_eq (by
      change ‖Lp.compMeasurePreserving (θ t) (hpres t) v‖ = 1 * ‖v‖
      rw [Lp.norm_compMeasurePreserving, one_mul])
  · intro v
    let g : ℝ≥0 → C(Y, Y) := fun t =>
      ⟨θ t, hc.comp (continuous_const.prodMk continuous_id)⟩
    have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
      (hc.comp ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd))
    exact continuous_const.compMeasurePreservingLp hg (fun t => hpres t) (by norm_num)

omit [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] in
/-- Common fixed pullback vectors are constant when invariant events have mass
zero or one, the level-event step in `dz-erg100`. -/
theorem flow_fixed_constant (Q : Measure Y) [IsProbabilityMeasure Q]
    (θ : ℝ → Y → Y) (h0 : ∀ y, θ 0 y = y)
    (hadd : ∀ s t y, θ (s + t) y = θ s (θ t y))
    (hpres : ∀ t, MeasurePreserving (θ t) Q Q)
    (herg : ∀ A : Set Y, MeasurableSet A →
      (∀ u : ℝ, ∀ᵐ y ∂Q, (θ u y ∈ A ↔ y ∈ A)) → Q A = 0 ∨ Q A = 1)
    (v : Lp ℝ 2 Q) (hv : ∀ t, flowPullback Q θ hpres t v = v) :
    ∃ c : ℝ, (v : Y → ℝ) =ᵐ[Q] fun _ => c := by
  -- Work with a measurable representative when forming level events.
  let f := (Lp.aestronglyMeasurable v).mk v
  have hf : Measurable f := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hvf : (v : Y → ℝ) =ᵐ[Q] f := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hpos (t : ℝ≥0) : ∀ᵐ y ∂Q, f (θ t y) = f y := by
    have h := Lp.coeFn_compMeasurePreserving v (hpres t)
    change (flowPullback Q θ hpres t v : Y → ℝ) =ᵐ[Q] _ at h
    rw [hv t] at h
    filter_upwards [h, hvf, (hpres t).quasiMeasurePreserving.ae hvf] with y hy hz hw
    exact hw.symm.trans (hy.symm.trans hz)
  -- Invert negative shifts one at a time; no uncountable intersection is used.
  have hall (u : ℝ) : ∀ᵐ y ∂Q, f (θ u y) = f y := by
    by_cases hu : 0 ≤ u
    · simpa only [Real.coe_toNNReal u hu] using hpos (Real.toNNReal u)
    · have hnu : 0 ≤ -u := le_of_lt (neg_pos.mpr (lt_of_not_ge hu))
      have hh := (hpres u).quasiMeasurePreserving.ae (hpos (Real.toNNReal (-u)))
      filter_upwards [hh] with y hy
      simpa only [Real.coe_toNNReal (-u) hnu, ← hadd, neg_add_cancel, h0] using hy.symm
  obtain ⟨c, hc⟩ : ∃ c : ℝ, f =ᵐ[Q] fun _ => c := by
    apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
    intro U hU
    have hA := hU.preimage hf
    have hi (u : ℝ) : ∀ᵐ y ∂Q, (θ u y ∈ f ⁻¹' U ↔ y ∈ f ⁻¹' U) := by
      filter_upwards [hall u] with y hy
      simp only [mem_preimage, hy]
    rcases herg (f ⁻¹' U) hA hi with hz | ho
    · right
      exact measure_eq_zero_iff_ae_notMem.mp hz
    · left
      have hz : Q (f ⁻¹' U)ᶜ = 0 := by
        rw [measure_compl hA (measure_ne_top Q _), ho, measure_univ, tsub_self]
      exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun y hy => by
        simpa only [mem_compl_iff, not_not, mem_preimage] using hy
  exact ⟨c, hvf.trans hc⟩

omit [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] in
/-- Pullback correlations are inner products of indicators, as in `dz-erg100`. -/
theorem flow_indicator_inner (Q : Measure Y) [IsProbabilityMeasure Q]
    (θ : ℝ → Y → Y) (hpres : ∀ t, MeasurePreserving (θ t) Q Q)
    (A B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) (t : ℝ≥0) :
    inner ℝ (indicatorConstLp 2 hA (measure_ne_top Q A) (1 : ℝ))
      (flowPullback Q θ hpres t
        (indicatorConstLp 2 hB (measure_ne_top Q B) (1 : ℝ))) =
      (Q (A ∩ θ t ⁻¹' B)).toReal := by
  change inner ℝ _ (Lp.compMeasurePreserving (θ t) (hpres t) _) = _
  rw [Lp.indicatorConstLp_compMeasurePreserving]
  exact L2.inner_indicatorConstLp_one_indicatorConstLp_one hA
    (hB.preimage (hpres t).measurable)

/-- Under ergodicity, the Hilbert averages of an event indicator converge to
its probability, the mean-space step of `dz-erg100`. -/
theorem flow_indicator_mean (Q : Measure Y) [IsProbabilityMeasure Q]
    (θ : ℝ → Y → Y) (hc : Continuous (fun q : ℝ × Y => θ q.1 q.2))
    (h0 : ∀ y, θ 0 y = y) (hadd : ∀ s t y, θ (s + t) y = θ s (θ t y))
    (hpres : ∀ t, MeasurePreserving (θ t) Q Q)
    (herg : ∀ A : Set Y, MeasurableSet A →
      (∀ u : ℝ, ∀ᵐ y ∂Q, (θ u y ∈ A ↔ y ∈ A)) → Q A = 0 ∨ Q A = 1)
    (B : Set Y) (hB : MeasurableSet B) :
    Tendsto (fun R : PositiveRadius => hilbertAverage (flowPullback Q θ hpres)
      (indicatorConstLp 2 hB (measure_ne_top Q B) (1 : ℝ)) R
      ((((flowPullback_semigroup Q θ hc h0 hadd hpres).2.2.2
        (indicatorConstLp 2 hB (measure_ne_top Q B) (1 : ℝ))).comp
          continuous_real_toNNReal).integrableOn_Icc)) radiusAtTop
      (𝓝 (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top Q univ)
        (Q B).toReal)) := by
  let v := indicatorConstLp 2 hB (measure_ne_top Q B) (1 : ℝ)
  let w := indicatorConstLp 2 (MeasurableSet.univ : MeasurableSet (univ : Set Y))
    (measure_ne_top Q univ) (1 : ℝ)
  obtain ⟨hzero, haddU, hnorm, hcont⟩ := flowPullback_semigroup Q θ hc h0 hadd hpres
  obtain ⟨_, p, hp, horth, hlim⟩ :=
    continuous_mean (flowPullback Q θ hpres) hzero haddU hnorm hcont v
  obtain ⟨c, hpc⟩ := flow_fixed_constant Q θ h0 hadd hpres herg p hp
  have hpeq : p = indicatorConstLp 2 MeasurableSet.univ (measure_ne_top Q univ) c := by
    apply Lp.ext
    exact hpc.trans ((indicatorConstLp_coeFn (p := 2) (μ := Q) (s := univ) (c := c)).mono fun y hy => by
      simpa only [indicator_of_mem (mem_univ y)] using hy.symm)
  have hw : ∀ t, flowPullback Q θ hpres t w = w := by
    intro t
    apply Lp.ext
    have he : (w : Y → ℝ) =ᵐ[Q] fun _ => 1 :=
      (indicatorConstLp_coeFn (p := 2) (μ := Q) (s := univ) (c := (1 : ℝ))).mono fun y hy => by
        simpa only [indicator_of_mem (mem_univ y)] using hy
    filter_upwards [Lp.coeFn_compMeasurePreserving w (hpres t), he,
      (hpres t).quasiMeasurePreserving.ae he] with y hy hz hh
    exact hy.trans (hh.trans hz.symm)
  -- Pair the orthogonality identity with the constant one to determine c.
  have hcval : c = (Q B).toReal := by
    have he := horth w hw
    rw [inner_sub_left, hpeq] at he
    dsimp [v, w] at he
    simp only [L2.inner_indicatorConstLp_indicatorConstLp, inter_univ, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_one, one_mul, Measure.real] at he
    linarith only [he]
  rw [hpeq, hcval] at hlim
  exact hlim

private theorem correlation_interval (Q : Measure Y) [IsProbabilityMeasure Q]
    (θ : ℝ → Y → Y) (hc : Continuous (fun q : ℝ × Y => θ q.1 q.2))
    (h0 : ∀ y, θ 0 y = y) (hadd : ∀ s t y, θ (s + t) y = θ s (θ t y))
    (hpres : ∀ t, MeasurePreserving (θ t) Q Q)
    (A B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (R : PositiveRadius) :
    IntegrableOn (fun t : ℝ => (Q (A ∩ θ t ⁻¹' B)).toReal) (Icc 0 (R : ℝ)) ∧
    (R : ℝ)⁻¹ * (∫ t in Icc 0 (R : ℝ), (Q (A ∩ θ t ⁻¹' B)).toReal) =
      inner ℝ (indicatorConstLp 2 hA (measure_ne_top Q A) (1 : ℝ))
        (hilbertAverage (flowPullback Q θ hpres)
          (indicatorConstLp 2 hB (measure_ne_top Q B) (1 : ℝ)) R
          ((((flowPullback_semigroup Q θ hc h0 hadd hpres).2.2.2
            (indicatorConstLp 2 hB (measure_ne_top Q B) (1 : ℝ))).comp
              continuous_real_toNNReal).integrableOn_Icc)) := by
  let a := indicatorConstLp 2 hA (measure_ne_top Q A) (1 : ℝ)
  let b := indicatorConstLp 2 hB (measure_ne_top Q B) (1 : ℝ)
  have hcont := (flowPullback_semigroup Q θ hc h0 hadd hpres).2.2.2 b
  have ht : Continuous (fun t : ℝ => flowPullback Q θ hpres (Real.toNNReal t) b) :=
    hcont.comp continuous_real_toNNReal
  have he (t : ℝ) (ht : t ∈ Icc 0 (R : ℝ)) :
      inner ℝ a (flowPullback Q θ hpres (Real.toNNReal t) b) =
        (Q (A ∩ θ t ⁻¹' B)).toReal := by
    simpa only [Real.coe_toNNReal t ht.1] using
      flow_indicator_inner Q θ hpres A B hA hB (Real.toNNReal t)
  constructor
  · exact ((continuous_const.inner ht).continuousOn.integrableOn_Icc).congr_fun
      he measurableSet_Icc
  · rw [hilbertAverage, inner_smul_right, ← integral_inner ht.continuousOn.integrableOn_Icc]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => (he t ht).symm)

/-- `dz-erg100`: for a jointly continuous measure-preserving real flow
on a Polish Borel probability space, ergodicity for the flow, with invariant events taken
modulo null sets separately for each time, is equivalent to Cesàro decorrelation of every
pair of events. -/
theorem continuous_flow_ergodicity_criterion
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (Q : Measure Y) [IsProbabilityMeasure Q]
    (θ : ℝ → Y → Y) (hc : Continuous (fun q : ℝ × Y => θ q.1 q.2))
    (h0 : ∀ y, θ 0 y = y) (hadd : ∀ s t y, θ (s + t) y = θ s (θ t y))
    (hpres : ∀ t, MeasurePreserving (θ t) Q Q) :
    (∀ A : Set Y, MeasurableSet A →
        (∀ u : ℝ, ∀ᵐ y ∂Q, (θ u y ∈ A ↔ y ∈ A)) → Q A = 0 ∨ Q A = 1) ↔
      ∀ A B : Set Y, MeasurableSet A → MeasurableSet B →
        (∀ R : ℝ, 0 < R → IntegrableOn
          (fun t : ℝ => (Q (A ∩ θ t ⁻¹' B)).toReal) (Set.Icc 0 R)) ∧
        Tendsto (fun R : ℝ => R⁻¹ * ∫ t in Set.Icc 0 R, (Q (A ∩ θ t ⁻¹' B)).toReal) atTop
          (𝓝 ((Q A).toReal * (Q B).toReal)) := by
  constructor
  · intro herg A B hA hB
    constructor
    · intro R hR
      exact (correlation_interval Q θ hc h0 hadd hpres A B hA hB ⟨R, hR⟩).1
    -- Apply the mean theorem to the second indicator and pair with the first.
    · have hm := flow_indicator_mean Q θ hc h0 hadd hpres herg B hB
      let a := indicatorConstLp 2 hA (measure_ne_top Q A) (1 : ℝ)
      have hi := ((continuous_const : Continuous (fun _ : Lp ℝ 2 Q => a)).inner (𝕜 := ℝ) continuous_id).tendsto
        (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top Q univ) (Q B).toReal)
      have hp : inner ℝ a
          (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top Q univ) (Q B).toReal) =
          (Q A).toReal * (Q B).toReal := by
        simp only [a, L2.inner_indicatorConstLp_indicatorConstLp, inter_univ,
          RCLike.inner_apply, conj_trivial, mul_one, smul_eq_mul, Measure.real]
      have hlim : Tendsto
          (fun R : PositiveRadius => (R : ℝ)⁻¹ *
            ∫ t in Icc 0 (R : ℝ), (Q (A ∩ θ t ⁻¹' B)).toReal)
          radiusAtTop (𝓝 ((Q A).toReal * (Q B).toReal)) := by
        have hh := hi.comp hm
        simp only [id_eq, hp] at hh
        exact hh.congr fun R => (correlation_interval Q θ hc h0 hadd hpres A B hA hB R).2.symm
      -- Lift large real radii into PositiveRadius; the two averages eventually coincide.
      let r : ℝ → PositiveRadius := fun R => ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1)⟩
      have hr : Tendsto r atTop radiusAtTop := by
        apply tendsto_comap_iff.mpr
        apply tendsto_atTop_mono (fun R => le_max_left R 1) tendsto_id
      apply (hlim.comp hr).congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      simp only [Function.comp_apply, r, max_eq_left hR]
  -- For an invariant event its self-correlation is its mass at every time.
  · intro hcorr A hA hinv
    have he (t : ℝ) : Q (A ∩ θ t ⁻¹' A) = Q A := by
      apply measure_congr
      filter_upwards [hinv t] with y hy
      exact propext ⟨fun h => h.1, fun h => ⟨h, hy.mpr h⟩⟩
    have hcst : Tendsto
        (fun R : ℝ => R⁻¹ * ∫ t in Icc 0 R, (Q (A ∩ θ t ⁻¹' A)).toReal)
        atTop (𝓝 (Q A).toReal) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
      simp only [he, integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hRpos.le,
        sub_zero, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]
    have hs : (Q A).toReal = (Q A).toReal * (Q A).toReal :=
      tendsto_nhds_unique hcst (hcorr A A hA hA).2
    have hz : (Q A).toReal = 0 ∨ (Q A).toReal = 1 := by
      have hh : (Q A).toReal * ((Q A).toReal - 1) = 0 := by nlinarith only [hs]
      rcases mul_eq_zero.mp hh with hh | hh
      · exact Or.inl hh
      · exact Or.inr (sub_eq_zero.mp hh)
    rcases hz with hz | ho
    · left
      exact (measureReal_eq_zero_iff (measure_ne_top Q A)).mp hz
    · right
      exact (ENNReal.toReal_eq_one_iff (Q A)).mp ho

end ErgodicTheory
