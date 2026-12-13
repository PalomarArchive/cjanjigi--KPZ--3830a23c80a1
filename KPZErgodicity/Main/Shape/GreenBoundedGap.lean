module

public import KPZErgodicity.Frozen.Main.GreenShape.GreenExpandingBox
public import KPZErgodicity.Frozen.Main.GreenShape.GreenShapeLogError
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Chaos.Moment.Weight
import GreensCDRP.Chaos.Law.Covariance
import GreensCDRP.MeasureTheory.ContinuousMapEvaluation
import GreensCDRP.WalshChaos.RnFieldCommonEvent
import PathLaws.Measure.FiniteEvaluationExt
import GreensCDRP.Frozen.Continuity.NormalizedGreenFieldSupAndReciprocalSupMomentsLe
import GreensCDRP.Continuity.FieldPointMoments
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

/-!
# Bounded-duration Green shape estimates

The integer-slab step of `thm:Z-cont`, equation `Z-cont1`. Time translation is
transferred through finite evaluation laws of the actual continuous field.
-/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- Time translation of the parameter domain in `Z-cont1`. -/
def greenTimeShift (u : ℝ) :
    C(↥GreensCDRP.timeOrderedQuadruples × ℝ,
      ↥GreensCDRP.timeOrderedQuadruples × ℝ) where
  toFun q := (⟨(q.1.1.1 + u, q.1.1.2.1, q.1.1.2.2.1 + u, q.1.1.2.2.2),
    add_le_add (show q.1.1.1 ≤ q.1.1.2.2.1 from q.1.2) (le_refl u)⟩, q.2)
  continuous_toFun := by fun_prop

/-- Simultaneous space-time translation of the ordered parameter domain. -/
def greenSpaceTimeShift (u z : ℝ) :
    C(↥GreensCDRP.timeOrderedQuadruples × ℝ,
      ↥GreensCDRP.timeOrderedQuadruples × ℝ) where
  toFun q := (⟨(q.1.1.1 + u, q.1.1.2.1 + z, q.1.1.2.2.1 + u, q.1.1.2.2.2 + z),
    add_le_add (show q.1.1.1 ≤ q.1.1.2.2.1 from q.1.2) (le_refl u)⟩, q.2)
  continuous_toFun := by fun_prop

/-- Finite evaluation laws are space-time-translation invariant, including zero
duration, as used in `Z-cont1`. -/
theorem normalizedGreenField_spaceTimeShift_fin_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (n : ℕ) (s y t x β : Fin n → ℝ) (hst : ∀ j, s j ≤ t j) (u z : ℝ) :
    IdentDistrib
      (fun ω j => Z ω (⟨(s j + u, y j + z, t j + u, x j + z), add_le_add (hst j) le_rfl⟩, β j))
      (fun ω j => Z ω (⟨(s j, y j, t j, x j), hst j⟩, β j)) P P := by
  classical
  obtain ⟨hZm, I, hI, hpt⟩ := hZ
  -- Apply the strict-duration chaos law to an auxiliary strict vector.
  let τ : Fin n → ℝ := fun j => if s j < t j then t j else s j + 1
  have hτ (j : Fin n) : s j < τ j := by
    dsimp only [τ]
    split_ifs with h
    · exact h
    · linarith
  choose V hV heq using fun j => (hpt (s j) (y j) (τ j) (x j) (β j) (hτ j).le).1 (hτ j)
  have hτu (j : Fin n) : s j + u < τ j + u := add_lt_add_of_lt_of_le (hτ j) le_rfl
  choose V' hV' heq' using fun j =>
    (hpt (s j + u) (y j + z) (τ j + u) (x j + z) (β j) (hτu j).le).1 (hτu j)
  have hlaw := (GreensCDRP.normalized_chaos_shift_joint_identDistrib
    P W I n s y τ x β u z V V' hW (fun k _ => hI k) hτ hV hV').1
  -- Discard auxiliary coordinates on the diagonal by replacing them by one.
  let mask : (Fin n → ℝ) → Fin n → ℝ :=
    fun v j => if s j < t j then v j else 1
  have hm : Measurable mask := Measurable.of_eval fun j => by
    dsimp only [mask]
    split_ifs
    · exact measurable_pi_apply j
    · exact measurable_const
  have hlaw' := hlaw.comp hm
  have hleft : (fun ω j => Z ω
      (⟨(s j + u, y j + z, t j + u, x j + z), add_le_add (hst j) le_rfl⟩, β j)) =ᵐ[P]
      fun ω => mask (fun j => 1 + V' j ω) := by
    simp only [Filter.EventuallyEq, funext_iff]
    apply ae_all_iff.2
    intro j
    by_cases h : s j < t j
    · filter_upwards [heq' j] with ω hω
      simpa only [mask, τ, h, ite_true] using hω
    · have he : s j = t j := le_antisymm (hst j) (le_of_not_gt h)
      filter_upwards [(hpt (s j + u) (y j + z) (t j + u) (x j + z) (β j)
        (add_le_add (hst j) le_rfl)).2.1 (congrArg (· + u) he)] with ω hω
      simpa only [mask, h, ite_false] using hω
  have hright : (fun ω j => Z ω (⟨(s j, y j, t j, x j), hst j⟩, β j)) =ᵐ[P]
      fun ω => mask (fun j => 1 + V j ω) := by
    simp only [Filter.EventuallyEq, funext_iff]
    apply ae_all_iff.2
    intro j
    by_cases h : s j < t j
    · filter_upwards [heq j] with ω hω
      simpa only [mask, τ, h, ite_true] using hω
    · filter_upwards [(hpt (s j) (y j) (t j) (x j) (β j) (hst j)).2.1
        (le_antisymm (hst j) (le_of_not_gt h))] with ω hω
      simpa only [mask, h, ite_false] using hω
  exact (IdentDistrib.of_ae_eq
    (Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).comp hZm).aemeasurable
      hleft).trans (hlaw'.trans (IdentDistrib.of_ae_eq
        (Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).comp hZm).aemeasurable
          hright).symm)

/-- The finite time-shift law of `Z-cont1` is the zero-space specialization. -/
theorem normalizedGreenField_timeShift_fin_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (n : ℕ) (s y t x β : Fin n → ℝ) (hst : ∀ j, s j ≤ t j) (u : ℝ) :
    IdentDistrib
      (fun ω j => Z ω (⟨(s j + u, y j, t j + u, x j), add_le_add (hst j) le_rfl⟩, β j))
      (fun ω j => Z ω (⟨(s j, y j, t j, x j), hst j⟩, β j)) P P := by
  simpa only [add_zero] using
    normalizedGreenField_spaceTimeShift_fin_identDistrib P W hW Z hZ n s y t x β hst u 0

/-- The continuous normalized field has the same law after space-time translation
(`Z-cont1`); this uses finite evaluations, with no map on the noise carrier. -/
theorem normalizedGreenField_spaceTimeShift_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (u z : ℝ) :
    IdentDistrib (fun ω => (Z ω).comp (greenSpaceTimeShift u z)) Z P P := by
  let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
    GreensCDRP.isClosed_orderedQuad.locallyCompactSpace
  have hm : Measurable (fun ω => (Z ω).comp (greenSpaceTimeShift u z)) :=
    ContinuousMap.measurable_iff_eval.2 fun q =>
      (ContinuousMap.measurable_eval (greenSpaceTimeShift u z q)).comp hZ.1
  -- Continuous-path laws are determined by their finite evaluation laws.
  apply PathLaws.identDistrib_continuous_of_fin_eval hm.aemeasurable hZ.1.aemeasurable
  intro n q
  simpa only [ContinuousMap.comp_apply, greenSpaceTimeShift, ContinuousMap.coe_mk,
    Prod.eta, Subtype.eta] using normalizedGreenField_spaceTimeShift_fin_identDistrib P W hW Z hZ n
    (fun j => (q j).1.1.1) (fun j => (q j).1.1.2.1)
    (fun j => (q j).1.1.2.2.1) (fun j => (q j).1.1.2.2.2)
    (fun j => (q j).2) (fun j => (q j).1.2) u z

/-- The continuous time-shift law of `Z-cont1` is the zero-space specialization. -/
theorem normalizedGreenField_timeShift_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (u : ℝ) :
    IdentDistrib (fun ω => (Z ω).comp (greenTimeShift u)) Z P P := by
  simpa only [greenSpaceTimeShift, greenTimeShift, ContinuousMap.coe_mk, add_zero] using
    normalizedGreenField_spaceTimeShift_identDistrib P W hW Z hZ u 0

/-- The extended powered supremum on a closed box, used for the positive and
reciprocal tails in `Z-cont1`. Negative powers assign infinity at nonpositive values. -/
noncomputable def greenBoxPowerSup (a T K : ℝ)
    (z : GreensCDRP.NormalizedGreenFunction) : ℝ≥0∞ :=
  ⨆ q : ↥(GreensCDRP.timeSpaceBox T K),
    ENNReal.ofReal (z (⟨q.1, q.2.1⟩, 1)) ^ a

/-- The box power supremum in `Z-cont1` is a measurable field readout. -/
theorem measurable_greenBoxPowerSup (a T K : ℝ) :
    Measurable (greenBoxPowerSup a T K) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro q
  exact (ENNReal.continuous_rpow_const.comp
    (ENNReal.continuous_ofReal.comp (continuous_eval_const _))).lowerSemicontinuous

/-- Finite evaluation invariance transfers the complete box supremum law,
including its reciprocal version (`Z-cont1`). -/
theorem greenBoxPowerSup_timeShift_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (a T K u : ℝ) :
    IdentDistrib (fun ω => greenBoxPowerSup a T K ((Z ω).comp (greenTimeShift u)))
      (fun ω => greenBoxPowerSup a T K (Z ω)) P P :=
  (normalizedGreenField_timeShift_identDistrib P W hW Z hZ u).comp
    (measurable_greenBoxPowerSup a T K)

/-- Shifted and unshifted slab tails have equal probabilities, as in the
integer-slab union in `Z-cont1`. -/
theorem greenBoxPowerSup_timeShift_tail_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (a T K u : ℝ) (r : ℝ≥0∞) :
    P {ω | r ≤ greenBoxPowerSup a T K ((Z ω).comp (greenTimeShift u))} =
      P {ω | r ≤ greenBoxPowerSup a T K (Z ω)} :=
  (greenBoxPowerSup_timeShift_identDistrib P W hW Z hZ a T K u).measure_mem_eq
    measurableSet_Ici

/-- Positive and reciprocal point moments control both fixed-horizon `D`
factors required by `Z-cont1`, using `GreensCDRP.rnField_point_moments_le`. -/
theorem green_point_moment_envelopes_bounded_width
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (T q : ℝ) (hT : 1 < T) (hq : 0 < q) :
    ∃ M : ℝ≥0∞, M < ∞ ∧
      (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
        ∫⁻ ω, GreensCDRP.momentWeight q (Z ω (⟨(0, 0, r, 0), hr.1⟩, 1)) ∂P) ≤ M ∧
      (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * T)),
        ∫⁻ ω, GreensCDRP.momentWeight (-q) (Z ω (⟨(0, 0, r, 0), hr.1⟩, 1)) ∂P) ≤ M := by
  -- Bound the actual point moments throughout the possible duration interval.
  obtain ⟨M, hM, hpt⟩ := GreensCDRP.rnField_point_moments_le Ω P W hW Z hZ
    (2 * T) 1 q (by linarith) le_rfl hq
  have hpos := GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ
  refine ⟨M, hM, iSup₂_le fun r hr => ?_, iSup₂_le fun r hr => ?_⟩
  · have hb := (hpt 0 0 r 0 1 hr.1 (by constructor <;> linarith)
      ⟨by linarith [hr.1], hr.2⟩ (by norm_num)).1
    refine (le_of_eq (lintegral_congr_ae ?_)).trans hb
    filter_upwards [hpos] with ω hω
    rw [GreensCDRP.momentWeight_of_pos hq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    rfl
  · have hb := (hpt 0 0 r 0 1 hr.1 (by constructor <;> linarith)
      ⟨by linarith [hr.1], hr.2⟩ (by norm_num)).2
    refine (le_of_eq (lintegral_congr_ae ?_)).trans hb
    filter_upwards [hpos] with ω hω
    have hz := hω 0 0 r 0 1 hr.1
    rw [GreensCDRP.momentWeight_of_neg (neg_lt_zero.mpr hq)]
    change ENNReal.ofReal (Z ω (⟨(0, 0, r, 0), hr.1⟩, 1)) ^ (-q) =
      ENNReal.ofReal ((Z ω (⟨(0, 0, r, 0), hr.1⟩, 1))⁻¹ ^ q)
    rw [ENNReal.ofReal_rpow_of_pos hz, Real.rpow_neg_eq_inv_rpow]

/-- A fixed integer moment gives polynomial spatial-radius bounds for both
slab suprema in `Z-cont1`, uniformly over every time translate. This uses
`GreensCDRP.normalizedGreenField_sup_and_reciprocal_sup_moments_le`. -/
theorem greenBoxPowerSup_slab_moments_le_width
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (T : ℝ) (hT : 1 < T) :
    ∃ k : ℕ, 0 < k ∧ ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ K : ℝ, 1 < K → ∀ u : ℝ,
      (∫⁻ ω, greenBoxPowerSup (k : ℝ) T K ((Z ω).comp (greenTimeShift u)) ∂P) ≤
        A * ENNReal.ofReal (K ^ (3 * k)) ∧
      (∫⁻ ω, greenBoxPowerSup (-(k : ℝ)) T K ((Z ω).comp (greenTimeShift u)) ∂P) ≤
        A * ENNReal.ofReal (K ^ (3 * k)) := by
  -- Choose a moment order and bound each point-moment factor for this width.
  obtain ⟨p₀, hp₀, hmom⟩ :=
    GreensCDRP.normalizedGreenField_sup_and_reciprocal_sup_moments_le
  obtain ⟨k, hk⟩ := exists_nat_gt p₀
  have hkp : (0 : ℝ) < k := hp₀.trans hk
  have hk0 : 0 < k := by exact_mod_cast hkp
  obtain ⟨C, hC, hmom⟩ := hmom k hk.le
  obtain ⟨M₁, hM₁, hD₁, -⟩ := green_point_moment_envelopes_bounded_width P W hW Z hZ T k hT hkp
  obtain ⟨M₂, hM₂, -, hD₂⟩ :=
    green_point_moment_envelopes_bounded_width P W hW Z hZ T (8 * k) hT (by positivity)
  obtain ⟨M₃, hM₃, hD₃, -⟩ :=
    green_point_moment_envelopes_bounded_width P W hW Z hZ T (2 * k) hT (by positivity)
  let b : ℝ≥0∞ := ENNReal.ofReal (C * (1 + |(1 : ℝ)|) ^ (k : ℝ) * T ^ (3 * k))
  let A : ℝ≥0∞ := b * M₁ + b * M₂ ^ (1 / 4 : ℝ) * M₃ ^ (3 / 2 : ℝ)
  have hAfin : A < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by finiteness) hM₁,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM₂.ne))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM₃.ne)⟩
  refine ⟨k, hk0, A, hAfin, fun K hK u => ?_⟩
  have hpos := GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ
  -- Positivity identifies the abstract weights with the powered supremum.
  have hweight : ∀ᵐ ω ∂P, ∀ (a : ℝ) (q : ↥(GreensCDRP.timeSpaceBox T K)),
      GreensCDRP.momentWeight a (Z ω (⟨q.1, q.2.1⟩, 1)) =
        ENNReal.ofReal (Z ω (⟨q.1, q.2.1⟩, 1)) ^ a := by
    filter_upwards [hpos] with ω hω
    intro a q
    have hz := hω q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 1 q.2.1
    simp only [GreensCDRP.momentWeight, not_le.mpr hz, and_false,
      abs_of_pos hz, ite_false]
    split_ifs with ha
    · rw [ha, ENNReal.rpow_zero]
    · rfl
  have hc : ENNReal.ofReal (C * (1 + |(1 : ℝ)|) ^ (k : ℝ) *
      (T * K) ^ (3 * (k : ℝ))) = b * ENNReal.ofReal (K ^ (3 * k)) := by
    rw [show (3 : ℝ) * (k : ℝ) = ((3 * k : ℕ) : ℝ) by norm_cast]
    simp only [Real.rpow_natCast]
    rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    simp only [b, Real.rpow_natCast]
  have hb := (hmom Ω P W hW Z hZ T K 2 hT hK (by norm_num)).2.2 1
  dsimp only at hb
  have hpow : ∀ a : ℝ,
      (∫⁻ ω, greenBoxPowerSup a T K (Z ω) ∂P) =
        ∫⁻ ω, ⨆ q : ↥(GreensCDRP.timeSpaceBox T K),
          GreensCDRP.momentWeight a (Z ω (⟨q.1, q.2.1⟩, 1)) ∂P := by
    intro a
    apply lintegral_congr_ae
    filter_upwards [hweight] with ω hω
    exact iSup_congr fun q => (hω a q).symm
  -- Transfer the bound to each time translate and absorb the finite factors.
  constructor
  · rw [(greenBoxPowerSup_timeShift_identDistrib P W hW Z hZ k T K u).lintegral_eq, hpow]
    refine hb.1.trans ?_
    change ENNReal.ofReal _ * _ ≤ _
    rw [hc]
    calc b * ENNReal.ofReal (K ^ (3 * k)) * _
        ≤ b * ENNReal.ofReal (K ^ (3 * k)) * M₁ := mul_le_mul_right hD₁ _
      _ = (b * M₁) * ENNReal.ofReal (K ^ (3 * k)) := by ac_rfl
      _ ≤ A * ENNReal.ofReal (K ^ (3 * k)) := mul_le_mul_left le_self_add _
  · rw [(greenBoxPowerSup_timeShift_identDistrib P W hW Z hZ (-(k : ℝ)) T K u).lintegral_eq,
      hpow]
    refine hb.2.trans ?_
    change ENNReal.ofReal _ * _ ^ (1 / 4 : ℝ) * _ ^ (3 / 2 : ℝ) ≤ _
    rw [hc]
    have hD₂' := hD₂
    rw [← neg_mul] at hD₂'
    calc b * ENNReal.ofReal (K ^ (3 * k)) * _ * _
        ≤ b * ENNReal.ofReal (K ^ (3 * k)) * M₂ ^ (1 / 4 : ℝ) * M₃ ^ (3 / 2 : ℝ) :=
          mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow hD₂' (by norm_num)) _)
            (ENNReal.rpow_le_rpow hD₃ (by norm_num))
      _ = (b * M₂ ^ (1 / 4 : ℝ) * M₃ ^ (3 / 2 : ℝ)) *
          ENNReal.ofReal (K ^ (3 * k)) := by ac_rfl
      _ ≤ A * ENNReal.ofReal (K ^ (3 * k)) := mul_le_mul_left le_add_self _

/-- Markov's inequality gives an exponential threshold factor for the two
slab tails in `Z-cont1`, uniformly over the slab location. -/
theorem greenBoxPowerSup_slab_tail_le_width
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (T : ℝ) (hT : 1 < T) :
    ∃ k : ℕ, 0 < k ∧ ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ K : ℝ, 1 < K → ∀ u r : ℝ,
      P ({ω | ENNReal.ofReal (Real.exp r) ≤
          greenBoxPowerSup (k : ℝ) T K ((Z ω).comp (greenTimeShift u))} ∪
        {ω | ENNReal.ofReal (Real.exp r) ≤
          greenBoxPowerSup (-(k : ℝ)) T K ((Z ω).comp (greenTimeShift u))}) ≤
        A * ENNReal.ofReal (K ^ (3 * k)) * ENNReal.ofReal (Real.exp (-r)) := by
  obtain ⟨k, hk, A, hA, hmom⟩ := greenBoxPowerSup_slab_moments_le_width P W hW Z hZ T hT
  refine ⟨k, hk, A + A, ENNReal.add_lt_top.mpr ⟨hA, hA⟩, fun K hK u r => ?_⟩
  -- Apply Markov to each measurable positive or reciprocal supremum.
  have htail (a : ℝ) (ha : a = (k : ℝ) ∨ a = -(k : ℝ)) :
      P {ω | ENNReal.ofReal (Real.exp r) ≤
        greenBoxPowerSup a T K ((Z ω).comp (greenTimeShift u))} ≤
        A * ENNReal.ofReal (K ^ (3 * k)) * ENNReal.ofReal (Real.exp (-r)) := by
    have hmeas := (greenBoxPowerSup_timeShift_identDistrib P W hW Z hZ a T K u).aemeasurable_fst
    refine (meas_ge_le_lintegral_div hmeas
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos r)) ENNReal.ofReal_ne_top).trans ?_
    rw [div_eq_mul_inv, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos r)]
    apply mul_le_mul_left
    rcases ha with rfl | rfl
    · exact (hmom K hK u).1
    · exact (hmom K hK u).2
  calc
    _ ≤ _ := measure_union_le _ _
    _ ≤ (A * ENNReal.ofReal (K ^ (3 * k)) * ENNReal.ofReal (Real.exp (-r))) +
        (A * ENNReal.ofReal (K ^ (3 * k)) * ENNReal.ofReal (Real.exp (-r))) :=
      add_le_add (htail k (Or.inl rfl)) (htail (-(k : ℝ)) (Or.inr rfl))
    _ = _ := by rw [add_mul, add_mul]


/-- The integer-slab union has summable exponential tails, so both powers are
eventually small on all slabs meeting an expanding box (`Z-cont1`). -/
theorem greenBoxPowerSup_slabs_eventually_lt_width
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (L : ℕ) (hL : 2 ≤ L) :
    ∃ k : ℕ, 0 < k ∧ ∀ (R : ℕ) (δ : ℝ), 0 < δ → ∀ᵐ ω ∂P,
      ∀ᶠ n : ℕ in atTop, ∀ m : ℤ,
        m ∈ Finset.Icc (-(((R + 2) * (n + 1) : ℕ) : ℤ)) ((R + 2) * (n + 1)) →
        greenBoxPowerSup (k : ℝ) L ((R + 2 : ℕ) * (n + 1 : ℕ))
          ((Z ω).comp (greenTimeShift m)) < ENNReal.ofReal (Real.exp (δ * (n + 1))) ∧
        greenBoxPowerSup (-(k : ℝ)) L ((R + 2 : ℕ) * (n + 1 : ℕ))
          ((Z ω).comp (greenTimeShift m)) < ENNReal.ofReal (Real.exp (δ * (n + 1))) := by
  classical
  obtain ⟨k, hk, A, hA, htail⟩ := greenBoxPowerSup_slab_tail_le_width P W hW Z hZ L (by exact_mod_cast hL)
  refine ⟨k, hk, fun R δ hδ => ?_⟩
  let D (n : ℕ) : ℕ := (R + 2) * (n + 1)
  let J (n : ℕ) := Finset.Icc (-(D n : ℤ)) (D n : ℤ)
  let E (n : ℕ) (m : ℤ) : Set Ω :=
    {ω | ENNReal.ofReal (Real.exp (δ * (n + 1))) ≤
      greenBoxPowerSup (k : ℝ) L (D n) ((Z ω).comp (greenTimeShift m))} ∪
    {ω | ENNReal.ofReal (Real.exp (δ * (n + 1))) ≤
      greenBoxPowerSup (-(k : ℝ)) L (D n) ((Z ω).comp (greenTimeShift m))}
  let B : ℝ≥0∞ := 3 * A * ENNReal.ofReal ((R + 2 : ℝ) ^ (3 * k + 1))
  have hLn (n : ℕ) : 1 < (D n : ℝ) := by
    have : 2 ≤ D n := by dsimp only [D]; nlinarith
    exact_mod_cast this
  -- There are at most three times the radius many integer slabs.
  have hcard (n : ℕ) : (J n).card ≤ 3 * D n := by
    have hc : (J n).card = 2 * D n + 1 := by
      change (Finset.Icc (-(D n : ℤ)) (D n : ℤ)).card = _
      rw [Int.card_Icc]
      omega
    rw [hc]
    have := hLn n
    have : 1 < D n := by exact_mod_cast this
    omega
  have hbound (n : ℕ) : P (⋃ m ∈ J n, E n m) ≤
      B * ENNReal.ofReal ((n + 1 : ℝ) ^ (3 * k + 1) * Real.exp (-δ * (n + 1))) := by
    calc
      _ ≤ ∑ m ∈ J n, P (E n m) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ J n, A * ENNReal.ofReal ((D n : ℝ) ^ (3 * k)) *
          ENNReal.ofReal (Real.exp (-(δ * (n + 1)))) :=
        Finset.sum_le_sum fun m _ => htail (D n) (hLn n) m (δ * (n + 1))
      _ ≤ (3 * (D n : ℝ≥0∞)) * (A * ENNReal.ofReal ((D n : ℝ) ^ (3 * k)) *
          ENNReal.ofReal (Real.exp (-(δ * (n + 1))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hcard n) _
      _ = _ := by
        rw [show -(δ * (n + 1 : ℝ)) = -δ * (n + 1) by ring]
        have he : (D n : ℝ) = (R + 2 : ℝ) * (n + 1) := by simp only [D, Nat.cast_mul,
          Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        calc
          _ = 3 * A * (ENNReal.ofReal (D n : ℝ) * ENNReal.ofReal ((D n : ℝ) ^ (3 * k)) *
              ENNReal.ofReal (Real.exp (-δ * (n + 1)))) := by
            rw [ENNReal.ofReal_natCast]
            ac_rfl
          _ = 3 * A * ENNReal.ofReal ((D n : ℝ) ^ (3 * k + 1) *
              Real.exp (-δ * (n + 1))) := by
            rw [pow_succ, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity)]
            ac_rfl
          _ = _ := by
            rw [he, mul_pow, mul_assoc ((R + 2 : ℝ) ^ (3 * k + 1)),
              ENNReal.ofReal_mul (by positivity)]
            exact (mul_assoc _ _ _).symm
  -- The polynomial factor is dominated by the exponential decay.
  have hs : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (3 * k + 1) *
      Real.exp (-δ * (n + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul (3 * k + 1) hδ)
  have hsum : (∑' n, P (⋃ m ∈ J n, E n m)) < ∞ := by
    refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by dsimp only [B]; finiteness) hs.tsum_ofReal_lt_top
  -- Borel--Cantelli removes all the bad slabs at large lattice scales.
  filter_upwards [ae_eventually_notMem hsum.ne] with ω hω
  filter_upwards [hω] with n hn
  intro m hm
  have hnot : ω ∉ E n m := fun he => hn (Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨hm, he⟩⟩)
  have hgood : greenBoxPowerSup (k : ℝ) L (D n) ((Z ω).comp (greenTimeShift m)) <
      ENNReal.ofReal (Real.exp (δ * (n + 1))) ∧
      greenBoxPowerSup (-(k : ℝ)) L (D n) ((Z ω).comp (greenTimeShift m)) <
      ENNReal.ofReal (Real.exp (δ * (n + 1))) :=
    ⟨lt_of_not_ge (fun h => hnot (Or.inl h)), lt_of_not_ge (fun h => hnot (Or.inr h))⟩
  simpa only [D, Nat.cast_mul] using hgood


/-- On one probability-one event, the uncentered logarithm is uniformly
sublinear on the exact expanding-box carrier at every fixed bounded duration
(`Z-cont1`), including the normalized diagonal. -/
theorem green_bounded_gap_log_eventually_lt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ _hz : green_positive (Z ω), ∀ C : ℝ, 0 < C → ∀ H : ℝ, 0 < H → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ+ in atTop, ∀ p : ↥(greenExpandingBox C n),
        p.1.1.2.2.1 - p.1.1.1 ≤ H →
          |Real.log (Z ω (p.1, 1))| < ε * (n : ℝ) := by
  classical
  choose k hk hslab using fun L : ℕ =>
    greenBoxPowerSup_slabs_eventually_lt_width P W hW Z hZ (L + 2) (by omega)
  have hall := ae_all_iff.2 fun L : ℕ => ae_all_iff.2 fun R : ℕ =>
    ae_all_iff.2 fun j : ℕ => hslab L R (1 / (j + 1)) (by positivity)
  -- Intersect only countably many widths, radii and thresholds.
  filter_upwards [hall, GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ] with ω hω hpos
  refine ⟨fun p => hpos p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 1 p.2,
    fun C hC H hH ε hε => ?_⟩
  obtain ⟨L, hL⟩ := exists_nat_gt (H + 1)
  have hkp : (0 : ℝ) < k L := by exact_mod_cast hk L
  obtain ⟨R, hR⟩ := exists_nat_gt (C + 1)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (mul_pos hε hkp)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω L R j)
  filter_upwards [eventually_ge_atTop (⟨N + 1, by omega⟩ : ℕ+)] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hnn : (n : ℕ) - 1 + 1 = n := Nat.sub_add_cancel n.pos
  have hnreal : (((n : ℕ) - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hnn
  have hnint : (((n : ℕ) - 1 : ℕ) : ℤ) + 1 = (n : ℕ) := by exact_mod_cast hnn
  have hns : N ≤ (n : ℕ) - 1 := by change N + 1 ≤ (n : ℕ) at hn; omega
  have hgood := hN ((n : ℕ) - 1) hns
  simp only [hnn, Nat.cast_add, Nat.cast_ofNat, hnreal, hnint] at hgood
  intro p hgap
  obtain ⟨hst, hs, ht, hy, hx⟩ := p.2
  change p.1.1.1 ≤ p.1.1.2.2.1 at hst
  -- The floor of the starting time selects a slab covering the whole duration.
  let m : ℤ := ⌊p.1.1.1⌋
  have hfloor : (m : ℝ) ≤ p.1.1.1 := Int.floor_le _
  have hceil : p.1.1.1 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hCn : 0 < C * (n : ℝ) := mul_pos hC hnpos
  have hradius : C * (n : ℝ) + 1 < (R + 2 : ℝ) * (n : ℝ) := by nlinarith
  have hm : m ∈ Finset.Icc (-(((R + 2) * (n : ℕ) : ℕ) : ℤ)) ((R + 2) * (n : ℕ)) := by
    rw [Finset.mem_Icc]
    have hml : -((R + 2 : ℝ) * (n : ℝ)) ≤ (m : ℝ) := by linarith [hs.1]
    have hmu : (m : ℝ) ≤ (R + 2 : ℝ) * (n : ℝ) := by linarith [hs.2]
    constructor
    · exact_mod_cast hml
    · exact_mod_cast hmu
  have hmem : (p.1.1.1 - m, p.1.1.2.1, p.1.1.2.2.1 - m, p.1.1.2.2.2) ∈
      GreensCDRP.timeSpaceBox (L + 2) ((R + 2 : ℝ) * (n : ℝ)) := by
    refine ⟨sub_le_sub_right hst _, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [hy.1, hy.2, hx.1, hx.2]
  let q : ↥(GreensCDRP.timeSpaceBox (L + 2) ((R + 2 : ℝ) * (n : ℝ))) := ⟨_, hmem⟩
  have heval : (Z ω).comp (greenTimeShift m) (⟨q.1, q.2.1⟩, 1) = Z ω (p.1, 1) := by
    simp only [ContinuousMap.comp_apply, greenTimeShift, ContinuousMap.coe_mk, q,
      sub_add_cancel]
  have hpow (a : ℝ) : ENNReal.ofReal (Z ω (p.1, 1)) ^ a ≤
      greenBoxPowerSup a (L + 2) ((R + 2 : ℝ) * (n : ℝ))
        ((Z ω).comp (greenTimeShift m)) := by
    rw [← heval]
    exact le_iSup (fun q : ↥(GreensCDRP.timeSpaceBox (L + 2) ((R + 2 : ℝ) * (n : ℝ))) =>
      ENNReal.ofReal (((Z ω).comp (greenTimeShift m)) (⟨q.1, q.2.1⟩, 1)) ^ a) q
  obtain ⟨hup, hlo⟩ := hgood m hm
  have hz := hpos p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 1 p.1.2
  -- Positive and reciprocal powers control the two signs of the logarithm.
  have hlogs (a : ℝ) (ha : ENNReal.ofReal (Z ω (p.1, 1)) ^ a <
      ENNReal.ofReal (Real.exp (1 / (j + 1) * (n : ℝ)))) :
      Real.log (Z ω (p.1, 1)) * a < 1 / (j + 1) * (n : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_pos hz, Real.rpow_def_of_pos hz,
      ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at ha
    exact ha
  have hp := hlogs (k L) ((hpow (k L)).trans_lt hup)
  have hn' := hlogs (-(k L : ℝ)) ((hpow (-(k L : ℝ))).trans_lt hlo)
  apply abs_lt.2
  constructor <;> nlinarith [mul_lt_mul_of_pos_right hj hnpos]


end KPZErgodicity
