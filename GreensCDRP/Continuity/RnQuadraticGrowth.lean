module

public import GreensCDRP.Continuity.FieldPointMoments
public import GreensCDRP.Continuity.ClosedBoxHolderTail
public import GreensCDRP.Polymer.Provider.P2PFiniteDimRNBoundsAux
import GreensCDRP.Continuity.Provider.RnHolder
import GreensCDRP.Continuity.Provider.RnHolderInverse
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Polymer.Provider.M2MBoundaryContinuityAux
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Quadratic growth for the density comparison

The refinement of `cor:growth` used in amended D3/POL-02: anchor at the time
diagonal, use a common Hölder exponent, then apply Markov and Borel–Cantelli.
The diagonal comparison does not introduce a spatial factor.
-/

@[expose] public section
namespace GreensCDRP
open MeasureTheory Filter Set
open scoped ENNReal Topology
universe u

/-- The diagonal convention in `eq:rnchaos` holds simultaneously at all diagonal
points of the continuous CDRP field (source lines 217, 233, 1043–1045). -/
theorem isRnField_diagonal_ae {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ s y x β : ℝ, Z ω (⟨(s, y, s, x), le_refl s⟩, β) = 1 := by
  simpa only [normalizedGreen] using isRnField_ae_normalizedGreen_diagonal Ω P W Z hZ

/-- Comparing with `(s,y,s,x,β)` leaves only the time term in the Hölder
denominator (`prop:rncont`, source lines 939–967; amended D3/POL-02). -/
theorem diagonal_holder_bound {T K B σ : ℝ} (hσ : 0 < σ)
    (f : ↥(timeSpaceBox T K ×ˢ Icc (-B) B) → ℝ)
    (hdiag : ∀ (s y x β : ℝ) (hm : ((s, y, s, x), β) ∈
      timeSpaceBox T K ×ˢ Icc (-B) B), f ⟨_, hm⟩ = 1)
    (q : ↥(timeSpaceBox T K ×ˢ Icc (-B) B)) :
    ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal ((2 * T) ^ σ) *
      endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Icc (-B) B) f := by
  let r : ↥(timeSpaceBox T K ×ˢ Icc (-B) B) :=
    ⟨((q.1.1.1, q.1.1.2.1, q.1.1.1, q.1.1.2.2.2), q.1.2),
      ⟨⟨le_refl q.1.1.1, q.2.1.2.1, q.2.1.2.1,
        q.2.1.2.2.2.1, q.2.1.2.2.2.2⟩, q.2.2⟩⟩
  have hr : f r = 1 := hdiag _ _ _ _ _
  have htri : ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal |f q - f r| := by
    have h := abs_sub_abs_le_abs_sub (f q) (f r)
    rw [hr, abs_one] at h
    calc
      _ ≤ ENNReal.ofReal (1 + |f q - f r|) := ENNReal.ofReal_le_ofReal (by rw [hr]; linarith)
      _ = _ := by rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  by_cases hqr : q = r
  · rw [hqr, hr, abs_one, ENNReal.ofReal_one]
    exact le_self_add
  have hst : q.1.1.1 < q.1.1.2.2.1 := by
    refine lt_of_le_of_ne q.2.1.1 ?_
    intro heq
    apply hqr
    apply Subtype.ext
    dsimp only [r]
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext heq.symm rfl))) rfl
  have hδ : 0 < |q.1.1.2.2.1 - q.1.1.1| ^ σ :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hst.ne')) _
  have hratio := le_iSup_of_le q (le_iSup_of_le r (le_iSup_of_le hqr le_rfl))
    (f := fun p => ⨆ r, ⨆ (_ : p ≠ r), ENNReal.ofReal (|f p - f r| /
      (|p.1.1.2.2.1 - r.1.1.2.2.1| ^ σ + |p.1.1.1 - r.1.1.1| ^ σ +
        |p.1.1.2.2.2 - r.1.1.2.2.2| ^ σ + |p.1.1.2.1 - r.1.1.2.1| ^ σ +
        |p.1.2 - r.1.2| ^ σ)))
  change _ ≤ endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Icc (-B) B) f at hratio
  dsimp only [r] at hratio
  simp only [sub_self, abs_zero, Real.zero_rpow hσ.ne', add_zero] at hratio
  have htime : |q.1.1.2.2.1 - q.1.1.1| ≤ 2 * T := by
    rw [abs_of_nonneg (sub_nonneg.mpr q.2.1.1)]
    linarith only [q.2.1.2.1.1, q.2.1.2.2.1.2]
  have hdiff : ENNReal.ofReal |f q - f r| ≤ ENNReal.ofReal ((2 * T) ^ σ) *
      endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Icc (-B) B) f := by
    calc
      _ = ENNReal.ofReal (|q.1.1.2.2.1 - q.1.1.1| ^ σ) *
          ENNReal.ofReal (|f q - f r| / |q.1.1.2.2.1 - q.1.1.1| ^ σ) := by
        rw [← ENNReal.ofReal_mul hδ.le, mul_div_cancel₀ _ hδ.ne']
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (abs_nonneg _) htime hσ.le)) hratio
  exact htri.trans (add_le_add le_rfl hdiff)

/-- For `lem:rndbd`, the endpoint factor is bounded by the first and last
quadratic edge factors, including `k=0` (source lines 1353–1358, amended POL-02).
The subsequent square absorption is `grid_quadratic_weight_sq_le`. -/
theorem grid_endpoint_weight_le_first_mul_last {k : ℕ} (z : Fin (k + 2) → ℝ) :
    1 + |z 0| ^ (2 : ℝ) + |z (Fin.last (k + 1))| ^ (2 : ℝ) ≤
      (1 + |z (0 : Fin (k + 1)).succ| ^ (2 : ℝ) + |z 0| ^ (2 : ℝ)) *
      (1 + |z (Fin.last k).succ| ^ (2 : ℝ) +
        |z (Fin.last k).castSucc| ^ (2 : ℝ)) := by
  simp only [Real.rpow_two, sq_abs, Fin.succ_last]
  have hf : 1 + z 0 ^ 2 ≤ 1 + z (0 : Fin (k + 1)).succ ^ 2 + z 0 ^ 2 := by
    linarith only [sq_nonneg (z (0 : Fin (k + 1)).succ)]
  have hl : 1 + z (Fin.last (k + 1)) ^ 2 ≤
      1 + z (Fin.last (k + 1)) ^ 2 + z (Fin.last k).castSucc ^ 2 := by
    linarith only [sq_nonneg (z (Fin.last k).castSucc)]
  calc
    _ ≤ (1 + z 0 ^ 2) * (1 + z (Fin.last (k + 1)) ^ 2) := by
      nlinarith only [mul_nonneg (sq_nonneg (z 0)) (sq_nonneg (z (Fin.last (k + 1))))]
    _ ≤ _ := mul_le_mul hf hl (by positivity) (by positivity)

/-- The common-exponent field and reciprocal seminorms have moments growing as
`K^140` (`prop:rncont`(i),(iii), source lines 939–967; `lem:mombd`, 699–718).
All time and temperature dependence is kept in the single finite constant. -/
theorem rnField_common_holder_moments_le
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (T B : ℝ) (hT : 1 ≤ T) (hB : 1 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : ℝ, 1 ≤ K →
      (∫⁻ ω, endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
        (timeSpaceBox T K ×ˢ Icc (-B) B)
        (fun q => Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)) ^ (140 : ℝ) ∂P) ≤
          ENNReal.ofReal (A * K ^ (140 : ℕ)) ∧
      (∫⁻ ω, endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
        (timeSpaceBox T K ×ˢ Icc (-B) B)
        (fun q => (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))⁻¹) ^ (140 : ℝ) ∂P) ≤
          ENNReal.ofReal (A * K ^ (140 : ℕ)) := by
  obtain ⟨C₁, hC₁, hm₁⟩ := Provider.normalizedGreenField_holder_moment_le.{u}
    140 (1/30) (1/30) (1/30) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hm₂⟩ := Provider.normalizedGreenField_inv_holder_moment_le_of_raised_order.{u}
    140 (1/30) (1/30) (1/30) (1/2) (1/4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 924 (by norm_num)
  -- The negative moment envelope in the reciprocal estimate is finite.
  let a : ℝ := -2 * 924 / (1/4)
  let D : ℝ≥0∞ := ⨆ (r : ℝ) (hr : r ∈ Icc 0 (2 * T)), ∫⁻ ω,
    (if a = 0 then 1 else if a < 0 ∧ Z ω (⟨(0, 0, r, 0), hr.1⟩, B) ≤ 0 then ∞
      else ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, B)| ^ a) ∂P
  obtain ⟨M, hM, hpoint⟩ := rnField_point_moments_le Ω P W hW Z hZ
    (2 * T) B (-a) (by linarith) hB (by norm_num [a])
  have hD : D < ∞ := by
    apply lt_of_le_of_lt (iSup_le fun r => iSup_le fun hr => ?_) hM
    calc
      _ = ∫⁻ ω, ENNReal.ofReal ((Z ω (⟨(0, 0, r, 0), hr.1⟩, B))⁻¹ ^ (-a)) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [isRnField_ae_positive Ω P W hW Z hZ] with ω hω
        have hp := hω 0 0 r 0 B hr.1
        simp only [show a ≠ 0 by norm_num [a], ite_false, show a < 0 by norm_num [a],
          not_le.mpr hp, and_false, abs_of_pos hp, ← Real.rpow_neg_eq_inv_rpow, neg_neg]
        exact ENNReal.ofReal_rpow_of_pos hp
      _ ≤ M := (hpoint 0 0 r 0 B hr.1 (by constructor <;> linarith)
        ⟨by linarith [hr.1], hr.2⟩ ⟨by linarith, le_rfl⟩).2
  let F : ℝ := C₁ * Real.exp (C₁ * B ^ (140 : ℝ) * T ^ ((140 : ℝ) / 4))
  let G : ℝ≥0∞ := ENNReal.ofReal
    (C₂ * Real.exp (C₂ * B ^ ((140 : ℝ) / (1/2)) * T ^ ((140 : ℝ) / (4 * (1/2))))) *
      D ^ (2 * (1/4 : ℝ) * 140 / 924)
  have hG : G ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD.ne)
  refine ⟨F + G.toReal, add_nonneg (by dsimp [F]; positivity) ENNReal.toReal_nonneg, ?_⟩
  intro K hK
  constructor
  · have h := hm₁ Ω P W hW Z hZ T K B hT hK hB
    change _ ≤ ENNReal.ofReal (F * K ^ (140 : ℝ)) at h
    rw [Real.rpow_ofNat] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right ENNReal.toReal_nonneg) (by positivity)))
  · have h := hm₂ Ω P W hW Z hZ T K B hT hK hB
    change _ ≤ ENNReal.ofReal (_ * K ^ (140 : ℝ)) * D ^ _ at h
    rw [Real.rpow_ofNat, ENNReal.ofReal_mul (by positivity), mul_right_comm] at h
    change _ ≤ G * ENNReal.ofReal (K ^ (140 : ℕ)) at h
    rw [← ENNReal.ofReal_toReal hG, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by dsimp [F]; positivity)) (by positivity)))

-- A countable dense subset of the nonzero-denominator pairs makes this
-- supremum measurable for any process with continuous sample paths.
private theorem measurable_common_holder {Ω : Type*} [MeasurableSpace Ω]
    (T K B : ℝ) (f : Ω → ↥(timeSpaceBox T K ×ˢ Icc (-B) B) → ℝ)
    (hf : ∀ q, Measurable (fun ω => f ω q)) (hc : ∀ ω, Continuous (f ω)) :
    Measurable (fun ω => endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
      (timeSpaceBox T K ×ˢ Icc (-B) B) (f ω)) := by
  let Γ := ↥(timeSpaceBox T K ×ˢ Icc (-B) B)
  let d : Γ × Γ → ℝ := fun p =>
    |p.1.1.1.2.2.1 - p.2.1.1.2.2.1| ^ (1/30 : ℝ) +
    |p.1.1.1.1 - p.2.1.1.1| ^ (1/30 : ℝ) +
    |p.1.1.1.2.2.2 - p.2.1.1.2.2.2| ^ (1/30 : ℝ) +
    |p.1.1.1.2.1 - p.2.1.1.2.1| ^ (1/30 : ℝ) +
    |p.1.1.2 - p.2.1.2| ^ (1/30 : ℝ)
  let J := {p : Γ × Γ // d p ≠ 0}
  let R : J → Ω → ℝ≥0∞ := fun p ω => ENNReal.ofReal
    (|f ω p.1.1 - f ω p.1.2| / d p.1)
  have hd : Continuous d := by
    dsimp only [d, Γ]
    fun_prop (disch := positivity)
  have hm : Measurable (fun ω => ⨆ p : J, R p ω) := by
    simp only [← iSup_apply]
    apply measurable_iSup_of_lowerSemicontinuous (f := R)
    · intro p
      exact ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp ((hf _).sub (hf _))).div_const _)
    · intro ω
      have hn : Continuous (fun p : J => |f ω p.1.1 - f ω p.1.2|) :=
        (((hc ω).comp (continuous_fst.comp continuous_subtype_val)).sub
          ((hc ω).comp (continuous_snd.comp continuous_subtype_val))).abs
      exact (ENNReal.continuous_ofReal.comp
        (hn.div (hd.comp continuous_subtype_val) (fun p => p.2))).lowerSemicontinuous
  have heq (ω : Ω) : endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
      (timeSpaceBox T K ×ˢ Icc (-B) B) (f ω) = ⨆ p : J, R p ω := by
    apply le_antisymm
    · refine iSup_le fun p => iSup_le fun q => iSup_le fun _ => ?_
      change ENNReal.ofReal (|f ω p - f ω q| / d (p, q)) ≤ _
      by_cases h : d (p, q) = 0
      · simp only [h, div_zero, ENNReal.ofReal_zero]; exact bot_le
      · exact le_iSup (fun p => R p ω) ⟨(p, q), h⟩
    · refine iSup_le fun p => ?_
      by_cases hp : p.1.1 = p.1.2
      · dsimp only [R]
        rw [hp, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]
        exact bot_le
      · exact le_iSup_of_le p.1.1 (le_iSup_of_le p.1.2 (le_iSup_of_le hp le_rfl))
  simpa only [← heq] using hm

private theorem aemeasurable_inv_common_holder
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (T K B : ℝ) :
    AEMeasurable (fun ω => endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
      (timeSpaceBox T K ×ˢ Icc (-B) B)
      (fun q => (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))⁻¹)) P := by
  classical
  obtain ⟨E, hEae, hEm, hE⟩ := Filter.IsMeasurablyGenerated.exists_measurable_subset
    (isRnField_ae_positive Ω P W hW Z hZ)
  let f := fun ω (q : ↥(timeSpaceBox T K ×ˢ Icc (-B) B)) =>
    if ω ∈ E then (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))⁻¹ else 1
  have hf : ∀ q, Measurable (fun ω => f ω q) := fun q =>
    Measurable.ite hEm (((continuous_eval_const _).measurable.comp hZ.1).inv) measurable_const
  have hc (ω : Ω) : Continuous (f ω) := by
    by_cases hω : ω ∈ E
    · dsimp only [f]; simp only [ite_eq_left hω]
      apply Continuous.inv₀ ((Z ω).continuous.comp (by fun_prop))
      intro q
      exact (hE hω _ _ _ _ _ q.2.1.1).ne'
    · simpa only [f, ite_eq_right hω] using (continuous_const : Continuous (fun _ => (1 : ℝ)))
  refine (measurable_common_holder T K B f hf hc).aemeasurable.congr ?_
  filter_upwards [hEae] with ω hω
  simp only [f, ite_eq_left hω]

-- Markov at the square of the dyadic radius leaves a summable geometric tail.
private theorem common_holder_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → ℝ≥0∞) (hY : ∀ n, AEMeasurable (Y n) P)
    (A : ℝ) (hA : 0 ≤ A)
    (hmom : ∀ n, ∫⁻ ω, Y n ω ^ (140 : ℝ) ∂P ≤
      ENNReal.ofReal (A * ((2 : ℝ)^n) ^ (140 : ℕ))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Y n ω ≤ ENNReal.ofReal (((2 : ℝ)^n)^2) := by
  have htail : ∀ n, P {ω | ENNReal.ofReal (((2 : ℝ)^n)^2) ≤ Y n ω} ≤
      ENNReal.ofReal (A * (((2 : ℝ)^140)⁻¹)^n) := by
    intro n
    have hk : 0 < (2 : ℝ)^n := by positivity
    have hc : 0 < (((2 : ℝ)^n)^2) ^ (140 : ℝ) := by positivity
    calc
      _ ≤ P {ω | ENNReal.ofReal ((((2 : ℝ)^n)^2) ^ (140 : ℝ)) ≤ Y n ω ^ (140 : ℝ)} := by
        apply measure_mono
        intro ω hω
        rw [← ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hk)]
        exact ENNReal.rpow_le_rpow hω (by norm_num)
      _ ≤ (∫⁻ ω, Y n ω ^ (140 : ℝ) ∂P) /
          ENNReal.ofReal ((((2 : ℝ)^n)^2) ^ (140 : ℝ)) :=
        meas_ge_le_lintegral_div
          (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hY n))
          (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A * ((2 : ℝ)^n)^140) /
          ENNReal.ofReal ((((2 : ℝ)^n)^2) ^ (140 : ℝ)) := by
        gcongr
        exact hmom n
      _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos hc]
        congr 1
        simp only [Real.rpow_ofNat, inv_pow, ← pow_mul]
        rw [show n * 2 * 140 = n * 140 + n * 140 by omega,
          show 140 * n = n * 140 by omega, pow_add]
        field_simp
  have hs : Summable (fun n : ℕ => A * (((2 : ℝ)^140)⁻¹)^n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left A
  have hfin : (∑' n, P {ω | ENNReal.ofReal (((2 : ℝ)^n)^2) ≤ Y n ω}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum htail)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hA (by positivity)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with n hn
  exact le_of_lt (lt_of_not_ge hn)

/-- Markov and Borel–Cantelli give simultaneous quadratic dyadic bounds for
both common-exponent seminorms (`cor:growth`, source lines 1047, 1074–1082;
the time-diagonal refinement is amended D3/POL-02). -/
theorem rnField_eventually_common_holder_le
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (T B : ℝ) (hT : 1 ≤ T) (hB : 1 ≤ B) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
        (timeSpaceBox T ((2 : ℝ)^n) ×ˢ Icc (-B) B)
        (fun q => Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)) ≤ ENNReal.ofReal (((2 : ℝ)^n)^2) ∧
      endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
        (timeSpaceBox T ((2 : ℝ)^n) ×ˢ Icc (-B) B)
        (fun q => (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))⁻¹) ≤ ENNReal.ofReal (((2 : ℝ)^n)^2) := by
  obtain ⟨A, hA, hm⟩ := rnField_common_holder_moments_le Ω P W hW Z hZ T B hT hB
  have hu := common_holder_eventually_le P _ (fun n =>
    (measurable_rnField_closed_box_holder Z hZ.1 _ _ _ _ _ _).aemeasurable)
    A hA (fun n => (hm _ (one_le_pow₀ (by norm_num))).1)
  have hi := common_holder_eventually_le P _ (fun n =>
    aemeasurable_inv_common_holder P W hW Z hZ _ _ _)
    A hA (fun n => (hm _ (one_le_pow₀ (by norm_num))).2)
  filter_upwards [hu, hi] with ω hu hi
  exact hu.and hi

/-- CDRP quadratic upper and lower bounds on one event for every positive time
and temperature window. This is the time-diagonal refinement of `cor:growth`
used by `lem:rndbd` (source lines 217, 939–967, 1047, 1353–1358; amended D3/POL-02).
Its conclusion is exactly the every-power premise specialized to exponent two. -/
theorem rnField_quadratic_bounds_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B →
        C⁻¹ * (1 + |x| ^ (2 : ℝ) + |y| ^ (2 : ℝ))⁻¹ ≤ Z ω (⟨(s, y, t, x), h⟩, β) ∧
          Z ω (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (2 : ℝ) + |y| ^ (2 : ℝ)) := by
  -- Intersect the countable cofinal windows before choosing any parameters.
  have hall := ae_all_iff.2 (fun m : ℕ => rnField_eventually_common_holder_le
    Ω P W hW Z hZ ((m : ℝ) + 2) ((m : ℝ) + 2)
    (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
    (by have := Nat.cast_nonneg (α := ℝ) m; linarith))
  filter_upwards [hall, isRnField_diagonal_ae P W Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hω hdiag hpos
  intro T B hT hB
  let m : ℕ := ⌈T + B⌉₊
  let U : ℝ := (m : ℝ) + 2
  have hU : 0 < U := by dsimp [U]; positivity
  have hTU : T ≤ U := by
    have := Nat.le_ceil (T + B)
    dsimp [U, m]; linarith
  have hBU : B ≤ U := by
    have := Nat.le_ceil (T + B)
    dsimp [U, m]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω m)
  let d : ℝ := (2 * U) ^ (1/30 : ℝ)
  let C : ℝ := (1 + d) * 4 * ((2 : ℝ)^N)^2
  have hd : 0 ≤ d := Real.rpow_nonneg (by positivity) _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro s y t x β h hs ht hβ
  simp only [Real.rpow_two, sq_abs]
  -- Enclose both endpoints in the first dyadic box above their maximum.
  let M : ℝ := max ((2 : ℝ)^N) (max |x| |y|)
  have hMN : (2 : ℝ)^N ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hMN
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hM1 (by norm_num : (1 : ℝ) < 2)
  let K : ℝ := (2 : ℝ)^(n + 1)
  have hNK : N ≤ n + 1 := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (hMN.trans hn'.le)
  have hK0 : 0 < K := by dsimp [K]; positivity
  have hK2M : K ≤ 2 * M := by dsimp [K]; rw [pow_succ]; linarith only [hn]
  have hxK : |x| ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hn'.le
  have hyK : |y| ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hn'.le
  let q : ↥(timeSpaceBox U K ×ˢ Icc (-U) U) :=
    ⟨((s, y, t, x), β), ⟨⟨h, ⟨by linarith [hs.1], hs.2.trans hTU⟩,
      ⟨by linarith [ht.1], ht.2.trans hTU⟩, abs_le.mp hyK, abs_le.mp hxK⟩,
      ⟨by linarith [hβ.1], hβ.2.trans hBU⟩⟩⟩
  -- The diagonal anchor has only a time difference, for both f=Z and f=1/Z.
  have anchor (f : ↥(timeSpaceBox U K ×ˢ Icc (-U) U) → ℝ)
      (h0 : ∀ (s y x β : ℝ) (hm : ((s, y, s, x), β) ∈
        timeSpaceBox U K ×ˢ Icc (-U) U), f ⟨_, hm⟩ = 1)
      (hh : endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
        (timeSpaceBox U K ×ˢ Icc (-U) U) f ≤ ENNReal.ofReal (K^2)) :
      |f q| ≤ 1 + d * K^2 := by
    have hb := (diagonal_holder_bound (by norm_num : (0 : ℝ) < 1/30) f h0 q).trans
      (add_le_add le_rfl (mul_le_mul' le_rfl hh))
    change ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal d * ENNReal.ofReal (K^2) at hb
    rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hd (sq_nonneg K))] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  have hu := anchor (fun p => Z ω (⟨p.1.1, p.2.1.1⟩, p.1.2))
    (fun s y x β _ => hdiag s y x β) (hN (n + 1) hNK).1
  have hi := anchor (fun p => (Z ω (⟨p.1.1, p.2.1.1⟩, p.1.2))⁻¹)
    (fun s y x β _ => by rw [hdiag s y x β, inv_one]) (hN (n + 1) hNK).2
  -- Absorb the initial dyadic radius into the single spatial quadratic weight.
  have hNsq : 1 ≤ ((2 : ℝ)^N)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hMsum : M^2 ≤ ((2 : ℝ)^N)^2 + x^2 + y^2 := by
    rcases max_cases ((2 : ℝ)^N) (max |x| |y|) with ⟨he, _⟩ | ⟨he, _⟩
    · dsimp only [M]; rw [he]; nlinarith only [sq_nonneg x, sq_nonneg y]
    · dsimp only [M]; rw [he]
      rcases max_cases |x| |y| with ⟨he', _⟩ | ⟨he', _⟩
      · rw [he', sq_abs]; nlinarith only [sq_nonneg ((2 : ℝ)^N), sq_nonneg y]
      · rw [he', sq_abs]; nlinarith only [sq_nonneg ((2 : ℝ)^N), sq_nonneg x]
  have hMsq : M^2 ≤ ((2 : ℝ)^N)^2 * (1 + x^2 + y^2) := by
    nlinarith only [hMsum, mul_le_mul_of_nonneg_right hNsq (sq_nonneg x),
      mul_le_mul_of_nonneg_right hNsq (sq_nonneg y)]
  have hKsq : K^2 ≤ 4 * ((2 : ℝ)^N)^2 * (1 + x^2 + y^2) := by
    have hh := pow_le_pow_left₀ hK0.le hK2M 2
    nlinarith only [hh, hMsq]
  have hlarge : 1 ≤ 4 * ((2 : ℝ)^N)^2 * (1 + x^2 + y^2) := by
    have := mul_le_mul_of_nonneg_left
      (show 1 ≤ 1 + x^2 + y^2 by nlinarith only [sq_nonneg x, sq_nonneg y])
      (show 0 ≤ ((2 : ℝ)^N)^2 by positivity)
    nlinarith only [this, hNsq]
  have hbound : 1 + d * K^2 ≤ C * (1 + x^2 + y^2) := by
    dsimp only [C]
    nlinarith only [hlarge, mul_le_mul_of_nonneg_left hKsq hd]
  have hz : 0 < Z ω (⟨(s, y, t, x), h⟩, β) := hpos s y t x β h
  have hu' : Z ω (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + x^2 + y^2) :=
    (le_abs_self _).trans (hu.trans hbound)
  have hi' : (Z ω (⟨(s, y, t, x), h⟩, β))⁻¹ ≤ C * (1 + x^2 + y^2) :=
    (le_abs_self _).trans (hi.trans hbound)
  refine ⟨?_, hu'⟩
  have hl := (inv_le_comm₀ hz (mul_pos hC (by positivity : 0 < 1 + x^2 + y^2))).mp hi'
  simpa only [mul_inv_rev, mul_comm] using hl

end GreensCDRP
end
