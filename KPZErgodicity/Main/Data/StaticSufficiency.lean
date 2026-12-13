module

public import KPZErgodicity.Frozen.Main.StaticData.InitialDatumSliceMeasure
public import KPZErgodicity.Frozen.Main.StaticData.LocallyBoundedAboveLog

public import KPZErgodicity.Main.Data.StaticSufficiencyAux
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.AppendixC.Reflection
public import KPZErgodicity.AppendixC.ZeroMembership

@[expose] public section

/-! Static sufficiency for positive Borel data in `specialW`, with Q1 and Q7. -/

namespace KPZErgodicity

open MeasureTheory Filter


example (f : AppendixC.InitialDatum) (r : AppendixC.NonpositiveTime) :
    initialDatumSliceMeasure f r =
      volume.withDensity (fun x => ENNReal.ofReal (f r x : ℝ)) := by
  rfl


example (g : ℝ → AppendixC.PositiveReal) :
    locally_bounded_above_log g ↔
      ∀ K : Set ℝ, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, Real.log (g x : ℝ) ≤ M := by
  rfl


end KPZErgodicity

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- A measurable positive profile with locally upper bounded logarithm is locally
integrable, as used for stationary data in `specialW` (Q7). -/
theorem static_locallyIntegrable
    (g : ℝ → PositiveReal) (hg : Measurable g) (hl : locally_bounded_above_log g) :
    LocallyIntegrable (fun x => (g x : ℝ)) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  -- Exponentiate the compact logarithmic bound to obtain a constant majorant.
  obtain ⟨M, hM⟩ := hl K hK
  refine Measure.integrableOn_of_bounded hK.measure_ne_top
    hg.subtype_val.aestronglyMeasurable (M := Real.exp M) ?_
  exact (ae_restrict_mem hK.measurableSet).mono fun x hx => by
    change ‖(g x : ℝ)‖ ≤ Real.exp M
    rw [Real.norm_eq_abs, abs_of_pos (g x).property]
    rw [← Real.exp_log (g x).property]
    exact Real.exp_le_exp.mpr (hM x hx)

/-- The compact core in `specialW` has positive finite mass. -/
theorem static_positive_finite_core
    (g : ℝ → PositiveReal) (hg : Measurable g)
    (hl : locally_bounded_above_log g) (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun x => (g x : ℝ)) (Icc (-c) c) volume ∧
    0 < ∫ x in Icc (-c) c, (g x : ℝ) := by
  have hint := (static_locallyIntegrable g hg hl).integrableOn_isCompact
    (k := Icc (-c) c) isCompact_Icc
  refine ⟨hint, ?_⟩
  -- Strict positivity on the whole interval makes its mass positive.
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => (g x).property.le)) hint).2
  have hs : Function.support (fun x => (g x : ℝ)) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact ne_of_gt (g x).property
  rw [hs, univ_inter, Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (by linarith)


/-- A stationary-data step in the sufficiency proof of `specialW`. -/
theorem static_stationary_zero_core
    (g : ℝ → PositiveReal) (hg : Measurable g) (hl : locally_bounded_above_log g) :
    w_zero_core (stationaryDatum g) 1 := by
  -- The fixed core mass is finite and strictly positive.
  obtain ⟨hi, hp⟩ := static_positive_finite_core g hg hl 1 zero_lt_one
  have hm : (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (g x : ℝ)) =
      ENNReal.ofReal (∫ x in Icc (-1 : ℝ) 1, (g x : ℝ)) :=
    (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => (g x).property.le)).symm
  refine ⟨Eventually.of_forall (fun _ => ⟨hi, ?_⟩), ?_⟩
  · change (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (g x : ℝ)) < ⊤
    rw [hm]
    exact ENNReal.ofReal_lt_top
  -- A constant finite logarithm divided by the time magnitude tends to zero.
  have ht : Tendsto (fun r : NegativeReal => |(r : ℝ)|⁻¹ *
      Real.log (∫ x in Icc (-1 : ℝ) 1, (g x : ℝ))) negativeInfinity (𝓝 0) := by
    have ha : Tendsto (fun r : NegativeReal => |(r : ℝ)|) negativeInfinity atTop :=
      tendsto_abs_atBot_atTop.comp tendsto_comap
    simpa only [Pi.inv_apply, zero_mul] using ha.inv_tendsto_atTop.mul_const
      (Real.log (∫ x in Icc (-1 : ℝ) 1, (g x : ℝ)))
  have : NeBot negativeInfinity := by
    apply NeBot.comap_of_range_mem (inferInstance : NeBot (atBot : Filter ℝ))
    rw [Subtype.range_coe_subtype]
    exact (eventually_lt_atBot (0 : ℝ)).mono fun _ hx => hx
  have he := (EReal.tendsto_coe.mpr ht)
  have heq : (fun r : NegativeReal => ((|(r : ℝ)|⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (g x : ℝ))) =
      (fun r : NegativeReal => ((|(r : ℝ)|⁻¹ *
        Real.log (∫ x in Icc (-1 : ℝ) 1, (g x : ℝ)) : ℝ) : EReal)) := by
    funext r
    rw [hm, ENNReal.log_ofReal_of_pos hp, EReal.coe_mul]
  change 0 ≤ liminf (fun r : NegativeReal => ((|(r : ℝ)|⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal (g x : ℝ))) negativeInfinity
  rw [heq, he.liminf_eq]
  rfl

/-- A stationary-data step in the sufficiency proof of `specialW`. -/
theorem static_reflected_positive_membership
    (g : ℝ → PositiveReal) (lam : ℝ) (hlam : lam < 0) :
    PositiveSlopeConditions (fun x => g (-x)) (-lam) ↔
    ((∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < |lam| ∧
      w1 (stationaryDatum g) lam δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 (stationaryDatum g) lam δ) ∧
      ∃ μ : ℝ, -1 < μ / lam ∧ w3 (stationaryDatum g) lam μ) := by
  -- Reflection preserves the cone width and negates the opposite-tail witness.
  unfold PositiveSlopeConditions
  rw [abs_of_neg hlam]
  have hc : (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < -lam ∧
      w1 (stationaryDatum (fun x => g (-x))) (-lam) δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        w2 (stationaryDatum (fun x => g (-x))) (-lam) δ) ↔
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < -lam ∧
      w1 (stationaryDatum g) lam δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 (stationaryDatum g) lam δ) := by
    simp_rw [(reflection_w g lam _ 0).1, (reflection_w g lam _ 0).2.1]
  rw [hc]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨μ, ha, hw⟩
    refine ⟨-μ, ?_, ?_⟩
    · simpa only [div_neg, neg_div] using ha
    · have hh := (reflection_w g lam 0 (-μ)).2.2
      simpa only [neg_neg] using hh.mp (by simpa only [neg_neg] using hw)
  · rintro ⟨μ, ha, hw⟩
    refine ⟨-μ, ?_, (reflection_w g lam 0 μ).2.2.mpr hw⟩
    simpa only [neg_div_neg_eq] using ha


end KPZErgodicity.AppendixC

namespace KPZErgodicity

open MeasureTheory Filter

open AppendixC

/-- The exterior tests in `def:initF` give an exponential bound outside a
compact interval at every sufficiently remote time. -/
theorem eventually_log_tail_of_mem_initial_data_class
    (lam : ℝ) (f : AppendixC.InitialDatum) (hf : f ∈ AppendixC.initialDataClass lam) :
    ∀ᶠ r : AppendixC.NegativeReal in AppendixC.negativeInfinity,
      ∃ C R : ℝ, 0 ≤ C ∧ ∀ x : ℝ, R ≤ |x| →
        Real.log (f ⟨r, r.property.le⟩ x : ℝ) ≤ C * (1 + |x|) := by
  by_cases hl : lam = 0
  · obtain ⟨δ, c, hδ, _, hw⟩ := hf.2.2.2 hl
    have ht := (hw δ hδ le_rfl).1
    have he := eventually_lt_of_limsup_lt (lt_of_le_of_lt ht
      (by norm_num : (0 : EReal) < (1 : ℝ)))
    filter_upwards [he] with r hr
    refine ⟨|(r : ℝ)| + 1, δ * |(r : ℝ)|, by positivity, ?_⟩
    intro x hx
    have hv := (le_iSup_of_le x (le_iSup_of_le hx le_rfl)).trans hr.le
    have hv' : Real.log (f ⟨r, r.property.le⟩ x : ℝ) /
        (|(r : ℝ)| + |x|) ≤ 1 := EReal.coe_le_coe_iff.mp hv
    have hm := (div_le_iff₀ (add_pos_of_pos_of_nonneg
      (abs_pos.mpr (ne_of_lt r.property)) (abs_nonneg x))).mp hv'
    nlinarith [abs_nonneg (r : ℝ), abs_nonneg x]
  · obtain ⟨⟨δ, hδ, _, _, hw2⟩, μ, _, hw3⟩ := hf.2.2.1 hl
    have he2 := eventually_lt_of_limsup_lt (lt_of_le_of_lt (hw2 δ hδ le_rfl)
      (by norm_num : (0 : EReal) < (1 : ℝ)))
    have he3 := eventually_lt_of_limsup_lt (lt_of_le_of_lt hw3
      (by norm_num : (0 : EReal) < (1 : ℝ)))
    filter_upwards [he2, he3] with r hr2 hr3
    refine ⟨|(r : ℝ)| + |lam| + |μ| + 1,
      (|lam| + δ) * |(r : ℝ)| + 1, by positivity, ?_⟩
    intro x hx
    have hden : 0 < |(r : ℝ)| + |x| :=
      add_pos_of_pos_of_nonneg (abs_pos.mpr (ne_of_lt r.property)) (abs_nonneg x)
    by_cases hs : 0 ≤ lam * x
    · have hext : δ ≤ |x / (r : ℝ) + lam| := by
        have hab : |x / (r : ℝ)| ≤ |x / (r : ℝ) + lam| + |lam| := by
          calc
            |x / (r : ℝ)| = |(x / (r : ℝ) + lam) - lam| := by
              rw [add_sub_cancel_right]
            _ ≤ |x / (r : ℝ) + lam| + |lam| := abs_sub _ _
        rw [abs_div] at hab
        have hm := (div_le_iff₀ (abs_pos.mpr (ne_of_lt r.property))).mp hab
        nlinarith only [hx, hm, abs_pos.mpr (ne_of_lt r.property)]
      have hv := (le_iSup_of_le x (le_iSup_of_le hs
        (le_iSup_of_le hext le_rfl))).trans hr2.le
      have hv' : (Real.log (f ⟨r, r.property.le⟩ x : ℝ) - lam * x) /
          (|(r : ℝ)| + |x|) ≤ 1 := EReal.coe_le_coe_iff.mp hv
      have hm := (div_le_iff₀ hden).mp hv'
      have hb : lam * x ≤ |lam| * |x| := by
        simpa only [abs_mul] using le_abs_self (lam * x)
      nlinarith [abs_nonneg (r : ℝ), abs_nonneg lam, abs_nonneg μ, abs_nonneg x]
    · have hs' : lam * x ≤ 0 := (not_le.mp hs).le
      have hv := (le_iSup_of_le x (le_iSup_of_le hs' le_rfl)).trans hr3.le
      have hv' : (Real.log (f ⟨r, r.property.le⟩ x : ℝ) - μ * x) /
          (|(r : ℝ)| + |x|) ≤ 1 := EReal.coe_le_coe_iff.mp hv
      have hm := (div_le_iff₀ hden).mp hv'
      have hb : μ * x ≤ |μ| * |x| := by
        simpa only [abs_mul] using le_abs_self (μ * x)
      nlinarith [abs_nonneg (r : ℝ), abs_nonneg lam, abs_nonneg μ, abs_nonneg x]

-- def:initF; eq:ICM. Uses: pr:IC:1, pi-rf, pr:buslim, th:weak-cv.
/-- Every member of the sealed class in `def:initF` has all sufficiently
remote slice measures in `eq:ICM`. The cutoff precedes all Gaussian-weight
tests inside `icm`. This supplies admissible inputs for `pr:IC:1` and
`pi-rf`, as used by `pr:buslim` and `th:weak-cv`. -/
-- DECISION D1: retain the sealed class and its eventual local integrability at every slope.
theorem eventually_slice_mem_icm_of_mem_initial_data_class_provider
    (lam : ℝ) (f : AppendixC.InitialDatum) (hf : f ∈ AppendixC.initialDataClass lam) :
    ∀ᶠ r : AppendixC.NegativeReal in AppendixC.negativeInfinity,
      initialDatumSliceMeasure f ⟨r, r.property.le⟩ ∈ GreensCDRP.icm := by
  -- Fix the time cutoff from the exterior tests and Q7 before choosing a Gaussian.
  filter_upwards [eventually_log_tail_of_mem_initial_data_class lam f hf, hf.2.1]
    with r hr hi
  obtain ⟨C, R, hC, ht⟩ := hr
  have hg := hf.1 ⟨r, r.property.le⟩
  have hgm : Measurable (fun x => ENNReal.ofReal (f ⟨r, r.property.le⟩ x : ℝ)) :=
    hg.subtype_val.ennreal_ofReal
  constructor
  · -- Strict positivity of the density excludes the zero measure.
    intro hz
    have hae := (withDensity_eq_zero_iff hgm.aemeasurable).mp hz
    obtain ⟨x, hx⟩ := hae.exists
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (f ⟨r, r.property.le⟩ x).property)) hx
  · intro a ha
    have hint := gaussian_weight_integrable_of_log_tail _ hg hi C R hC ht a ha
    change (∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x ^ 2)))
      ∂volume.withDensity (fun x => ENNReal.ofReal (f ⟨r, r.property.le⟩ x : ℝ))) < ⊤
    rw [lintegral_withDensity_eq_lintegral_mul _ hgm (by fun_prop)]
    have heq : (fun x => ENNReal.ofReal (f ⟨r, r.property.le⟩ x : ℝ) *
        ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) =
        (fun x => ENNReal.ofReal (Real.exp (-(a * x ^ 2)) *
          (f ⟨r, r.property.le⟩ x : ℝ))) := by
      funext x
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    change (∫⁻ x, ENNReal.ofReal (f ⟨r, r.property.le⟩ x : ℝ) *
      ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) < ⊤
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => (mul_pos (Real.exp_pos _) (f ⟨r, r.property.le⟩ x).property).le)]
    exact ENNReal.ofReal_lt_top

-- specialW; G1–G3. Generalization of the sufficient direction only.
/-- Static sufficiency extending `specialW`: positive Borel data
with locally upper bounded logarithm and the applicable growth test `G1`, `G2`,
or `G3` give a member of the sealed class `def:initF`.
The logarithm need not have a lower bound on compact sets. -/
-- DECISION D1: the conclusion uses the sealed class with Q1 and Q7 already applied.
theorem stationary_datum_mem_initial_data_class_of_locally_bounded_above_log_impl
    (lam : ℝ) (g : ℝ → AppendixC.PositiveReal) (hg : Measurable g)
    (hlog : locally_bounded_above_log g)
    (hG1 : 0 < lam → AppendixC.g1 g lam)
    (hG2 : lam < 0 → AppendixC.g2 g lam)
    (hG3 : lam = 0 → AppendixC.g3 g) :
    AppendixC.stationaryDatum g ∈ AppendixC.initialDataClass lam := by
  have hlocal := AppendixC.static_locallyIntegrable g hg hlog
  have hcore := AppendixC.static_stationary_zero_core g hg hlog
  have hlr : locally_bounded_above_log (fun x => g (-x)) := by
    intro K hK
    obtain ⟨M, hM⟩ := hlog ((fun x : ℝ => -x) '' K) (hK.image continuous_neg)
    exact ⟨M, fun x hx => hM (-x) ⟨x, hx, rfl⟩⟩
  -- At positive slope, the ray conditions give exactly the shared class witnesses.
  have hpos (hp : 0 < lam) :
      ((∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < |lam| ∧
        w1 (stationaryDatum g) lam δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 (stationaryDatum g) lam δ) ∧
        ∃ μ : ℝ, -1 < μ / lam ∧ w3 (stationaryDatum g) lam μ) ↔ g1 g lam := by
    rw [abs_of_pos hp]
    exact ⟨g1_of_positiveSlopeConditions g lam hp,
      static_positiveSlopeConditions_of_g1 g hlog lam hp⟩
  -- Negative slope is the positive result after reflection.
  have hneg (hn : lam < 0) :
      ((∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < |lam| ∧
        w1 (stationaryDatum g) lam δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → w2 (stationaryDatum g) lam δ) ∧
        ∃ μ : ℝ, -1 < μ / lam ∧ w3 (stationaryDatum g) lam μ) ↔ g2 g lam := by
    rw [← static_reflected_positive_membership g lam hn,
      ← g1_reflection_iff_g2 g lam hn]
    exact ⟨g1_of_positiveSlopeConditions _ (-lam) (neg_pos.mpr hn),
      static_positiveSlopeConditions_of_g1 _ hlr (-lam) (neg_pos.mpr hn)⟩
  -- At zero slope the tail equivalence combines with one fixed positive core.
  have hzero :
      (∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          w_zero_tail (stationaryDatum g) δ ∧ w_zero_core (stationaryDatum g) c) ↔
      g3 g := by
    constructor
    · rintro ⟨δ₀, c, hδ₀, _, hw⟩
      exact (zero_tail_iff g).mp ⟨δ₀, hδ₀, fun δ hd he => (hw δ hd he).1⟩
    · intro hz
      obtain ⟨δ₀, hδ₀, hw⟩ := (zero_tail_iff g).mpr hz
      exact ⟨δ₀, 1, hδ₀, zero_lt_one, fun δ hd he => ⟨hw δ hd he, hcore⟩⟩
  refine ⟨fun _ => hg, Eventually.of_forall (fun _ => hlocal), ?_, ?_⟩
  · intro he
    rcases lt_or_gt_of_ne he with hm | hm
    · exact (hneg hm).mpr (hG2 hm)
    · exact (hpos hm).mpr (hG1 hm)
  · intro he
    exact hzero.mpr (hG3 he)



end KPZErgodicity

end
