module

public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Convergence.QuarticTail
import GreensCDRP.Convergence.PartitionKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

/-! Initial-coordinate events in the mixture argument of `prop:conv:weak`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

/-- In `prop:conv:weak`, endpoint pinning reduces the initial-coordinate tail
of the mixture to a tail in its initial boundary variable, using `eq:m2mdef`. -/
theorem m2m_initial_tail_eq (z : NormalizedGreenFunction) (β s t : ℝ)
    (h : s < t) (μ ζ : Measure ℝ) (Q : ℝ → ℝ → PathLaw s t)
    (M : PathLaw s t) (hM : IsM2MPolymer z β s t h μ ζ Q M)
    (hpins : ∀ y x, (Q y x).toMeasure
      {X | X (⟨s, le_rfl, h.le⟩ : ↥(Icc s t)) = y} = 1) (R : ℝ) :
    M.toMeasure {X | R < |X (⟨s, le_rfl, h.le⟩ : ↥(Icc s t))|} =
      (measureToMeasurePartitionFunction z β s t h μ ζ)⁻¹ *
        ∫⁻ y, ∫⁻ x,
          ENNReal.ofReal (heat (t - s) (x - y) *
            z (⟨(s, y, t, x), h.le⟩, β)) *
            (if R < |y| then 1 else 0) ∂ζ ∂μ := by
  let u : ↥(Icc s t) := ⟨s, le_rfl, h.le⟩
  have hev : Measurable (fun X : Path s t => X u) :=
    (continuous_eval_const u).measurable
  have hA : MeasurableSet {X : Path s t | R < |X u|} :=
    measurableSet_lt measurable_const ((continuous_eval_const u).abs.measurable)
  -- Read the Borel event through the defining mixture relation.
  rw [(hM.2.2.2.2 _ hA).2]
  congr 1
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  congr 1
  -- The initial evaluation is almost surely the prescribed initial endpoint.
  have hpin : ∀ᵐ X ∂(Q y x).toMeasure, X u = y :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun hev measurable_const)).2 (hpins y x)
  have heq : {X : Path s t | R < |X u|} =ᵐ[(Q y x).toMeasure]
      {X : Path s t | R < |y|} := by
    filter_upwards [hpin] with X hX
    simp only [hX]
  rw [measure_congr heq]
  split_ifs with hy
  · simp only [hy, ofPred_true, measure_univ]
  · simp only [hy, ofPred_false, measure_empty]

/-- The normalizer step in `prop:conv:weak`: positive convergent masses have
a common strictly positive lower bound, including every early term. -/
theorem exists_pos_le_of_tendsto_pos (a : ℕ → ℝ) (b : ℝ)
    (ha : ∀ n, 0 < a n) (hb : 0 < b)
    (hab : Filter.Tendsto a Filter.atTop (nhds b)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ a n := by
  -- Minimize on the compact set consisting of the sequence and its limit.
  obtain ⟨c, hc, hmin⟩ := hab.isCompact_insert_range.exists_isMinOn
    (insert_nonempty b (range a)) continuous_id.continuousOn
  refine ⟨c, ?_, fun n => hmin (mem_insert_of_mem b (mem_range_self n))⟩
  rcases hc with rfl | ⟨n, rfl⟩
  · exact hb
  · exact ha n

/-- `prop:conv:weak`: the critical joint moment and quartic growth give
uniform tails for the initial coordinate of the endpoint mixtures. -/
theorem m2m_initial_tail_le_uniformly_of_lower_bound (z : NormalizedGreenFunction)
    (s t β : ℝ) (h : s < t) (p : ℝ≥0) (hp : 4 < (p : ℝ))
    (μn ζn : ℕ → Measure ℝ) (βn : ℕ → ℝ)
    (hweight : ∃ a : ℝ, a ≤ 1 / (2 * (t - s)) ∧
      (⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
          Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n) < ∞)
    (hμ : ∀ n, IsLocallyFiniteMeasure (μn n)) (hζ : ∀ n, IsLocallyFiniteMeasure (ζn n))
    (hβ : Tendsto βn atTop (𝓝 β)) (Mn : ℕ → PathLaw s t)
    (hMn : ∀ n, ∃ Q, IsM2MPolymer z (βn n) s t h (μn n) (ζn n) Q (Mn n))
    (hquartic : ∀ T B : ℝ, 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen z β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (c : ℝ) (hc : 0 < c)
    (hcn : ∀ n, c ≤ (measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n)).toReal)
    (pins : ∀ n y x (Q : PathLaw s t), IsP2PPolymer z (βn n) s y t x h Q →
      Q.toMeasure {X | X (⟨s, le_rfl, h.le⟩ : ↥(Icc s t)) = y} = 1 ∧
      Q.toMeasure {X | X (⟨t, h.le, le_rfl⟩ : ↥(Icc s t)) = x} = 1)
    (ρ : ℝ≥0∞) (hρ : 0 < ρ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n,
      (Mn n).toMeasure {X | R < |X (⟨s, le_rfl, h.le⟩ : ↥(Icc s t))|} ≤ ρ := by
  by_cases hρtop : ρ = ∞
  · subst ρ
    exact ⟨0, le_rfl, fun _ => le_top⟩
  have hρreal : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' hρtop
  -- Put the convergent temperatures and fixed times in one growth window.
  obtain ⟨b, hb⟩ := hβ.abs.bddAbove_range
  let T := |s| + |t| + 2
  let B := |b| + 2
  have hT : 1 < T := by dsimp only [T]; linarith [abs_nonneg s, abs_nonneg t]
  have hB : 1 < B := by dsimp only [B]; linarith [abs_nonneg b]
  have hs : s ∈ Icc (-T) T := by
    dsimp only [T]
    constructor <;> linarith [le_abs_self s, neg_le_abs s, abs_nonneg t]
  have ht : t ∈ Icc (-T) T := by
    dsimp only [T]
    constructor <;> linarith [le_abs_self t, neg_le_abs t, abs_nonneg s]
  have hβbox (n : ℕ) : βn n ∈ Icc (-B) B := by
    apply abs_le.mp
    exact (hb (mem_range_self n)).trans (by dsimp only [B]; linarith [le_abs_self b])
  obtain ⟨C, hC, hpoly⟩ := hquartic T B hT hB
  obtain ⟨a, ha, hD⟩ := hweight
  let D : ℝ≥0∞ := ⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
    ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
      Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n
  let H : ℝ := (Real.sqrt (2 * Real.pi * (t - s)))⁻¹
  have hH : 0 < H := by dsimp only [H]; positivity
  let η := ρ.toReal * c / (H * D.toReal + 1)
  have hη : 0 < η := by dsimp only [η]; positivity
  -- The quartic-to-p ratio tends to zero at rate R^(4-p).
  have hdec : Tendsto (fun R : ℝ => C * (3 * R ^ (4 - (p : ℝ)))) atTop (𝓝 0) := by
    have hr := tendsto_rpow_neg_atTop (show 0 < (p : ℝ) - 4 by linarith)
    have he : -((p : ℝ) - 4) = 4 - (p : ℝ) := by ring
    simpa only [he, mul_zero] using (hr.const_mul 3).const_mul C
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hdec.eventually_lt_const hη)
  let R := max R₀ 1
  have hR : 1 ≤ R := le_max_right _ _
  have hsmall : C * (3 * R ^ (4 - (p : ℝ))) ≤ η :=
    (hR₀ R (le_max_left _ _)).le
  refine ⟨R, zero_le_one.trans hR, fun n => ?_⟩
  obtain ⟨Q, hQ⟩ := hMn n
  rw [m2m_initial_tail_eq z (βn n) s t h (μn n) (ζn n) Q (Mn n) hQ
    (fun y x => (pins n y x (Q y x) (hQ.2.1 y x)).1) R]
  let g (x y : ℝ) := (1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
    Real.exp (-(a * (x - y) ^ 2))
  have hg : Continuous (Function.uncurry g) := by
    dsimp only [g, Function.uncurry]
    fun_prop (disch := linarith only [hp])
  have : IsLocallyFiniteMeasure (μn n) := hμ n
  have : IsLocallyFiniteMeasure (ζn n) := hζ n
  -- On the initial tail, dominate the Green weight by the critical p-weight.
  have hpoint (y x : ℝ) :
      ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, βn n)) *
        (if R < |y| then 1 else 0) ≤
      ENNReal.ofReal (H * η) * ENNReal.ofReal (g x y) := by
    split_ifs with hy
    · rw [mul_one, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hz : z (⟨(s, y, t, x), h.le⟩, βn n) ≤
          η * (1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) := by
        calc
          _ ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) :=
            (le_abs_self _).trans (hpoly s y t x (βn n) h.le hs ht (hβbox n))
          _ ≤ C * ((3 * R ^ (4 - (p : ℝ))) *
              (1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (quartic_le_joint_weight_on_tail p R x y hp hR (hy.le.trans (le_max_right _ _))) hC.le
          _ = (C * (3 * R ^ (4 - (p : ℝ)))) *
              (1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
      have hheat := heat_le_gaussian_weight_of_gap (sub_pos.mpr h) le_rfl ha (x - y)
      have hheat0 : 0 ≤ heat (t - s) (x - y) := by
        rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h)), mul_one]
        positivity
      calc
        _ ≤ heat (t - s) (x - y) * (η * (1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hz hheat0
        _ ≤ (H * Real.exp (-(a * (x - y) ^ 2))) *
            (η * (1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hheat (by positivity)
        _ = _ := by dsimp only [g]; ring
    · simp only [mul_zero, zero_le]
  -- Integrate and swap the nonnegative endpoint integrals to use the given bound.
  have htail : (∫⁻ y, ∫⁻ x,
      ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, βn n)) *
        (if R < |y| then 1 else 0) ∂ζn n ∂μn n) ≤ ENNReal.ofReal (H * η) * D := by
    calc
      _ ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal (H * η) * ENNReal.ofReal (g x y) ∂ζn n ∂μn n :=
        lintegral_mono fun y => lintegral_mono fun x => hpoint y x
      _ = ENNReal.ofReal (H * η) * ∫⁻ y, ∫⁻ x, ENNReal.ofReal (g x y) ∂ζn n ∂μn n := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext y
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (H * η) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (g x y) ∂μn n ∂ζn n := by
        congr 1
        exact (lintegral_lintegral_swap hg.measurable.ennreal_ofReal.aemeasurable).symm
      _ ≤ _ := mul_le_mul_right (show (∫⁻ x, ∫⁻ y, ENNReal.ofReal (g x y) ∂μn n ∂ζn n) ≤ D from
        le_iSup (fun k : ℕ => ∫⁻ x, ∫⁻ y, ENNReal.ofReal (g x y) ∂μn k ∂ζn k) n) _
  -- Divide by the common positive lower mass and choose η to meet the budget.
  have hmass : ENNReal.ofReal c ≤ measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n) := by
    exact (ENNReal.ofReal_le_ofReal (hcn n)).trans ENNReal.ofReal_toReal_le
  calc
    _ ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal (H * η) * D) :=
      mul_le_mul (ENNReal.inv_le_inv.mpr hmass) htail zero_le zero_le
    _ ≤ ρ := by
      have hDfinite : D < ∞ := hD
      rw [← ENNReal.ofReal_toReal hDfinite.ne, ← ENNReal.ofReal_inv_of_pos hc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_toReal hρtop]
      apply ENNReal.ofReal_le_ofReal
      have hden : 0 < H * D.toReal + 1 := by positivity
      calc
        c⁻¹ * (H * η * D.toReal) ≤ c⁻¹ * (η * (H * D.toReal + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
          nlinarith only [hη]
        _ = ρ.toReal := by dsimp only [η]; field_simp [hc.ne', hden.ne']

/-- `prop:conv:weak`: the original tail interface, retained with its complete
normalizer-convergence premises. The tail estimate itself uses only a common
positive lower bound. -/
theorem m2m_initial_tail_le_uniformly (z : NormalizedGreenFunction)
    (s t β : ℝ) (h : s < t) (p : ℝ≥0) (hp : 24 < p)
    (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ) (βn : ℕ → ℝ)
    (_hmem : ∀ n : ℕ, (μn n, ζn n) ∈ icmm p) (_hmem₀ : (μ, ζ) ∈ icmm p)
    (hweight : ∃ a : ℝ, a ≤ 1 / (2 * (t - s)) ∧
      (⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
          Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n) < ∞)
    (hμ : TendstoVaguely μn μ) (hζ : TendstoVaguely ζn ζ)
    (hβ : Tendsto βn atTop (𝓝 β))
    (Mn : ℕ → PathLaw s t) (M : PathLaw s t)
    (hMn : ∀ n : ℕ, ∃ Q, IsM2MPolymer z (βn n) s t h (μn n) (ζn n) Q (Mn n))
    (_hM : ∃ Q, IsM2MPolymer z β s t h μ ζ Q M)
    (hquartic : ∀ T B : ℝ, 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen z β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (hpos : 0 < (measureToMeasurePartitionFunction z β s t h μ ζ).toReal)
    (hposn : ∀ n, 0 < (measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n)).toReal)
    (hlim : Tendsto (fun n => (measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n)).toReal)
      atTop (𝓝 (measureToMeasurePartitionFunction z β s t h μ ζ).toReal))
    (pins : ∀ n y x (Q : PathLaw s t), IsP2PPolymer z (βn n) s y t x h Q →
      Q.toMeasure {X | X (⟨s, le_rfl, h.le⟩ : ↥(Icc s t)) = y} = 1 ∧
      Q.toMeasure {X | X (⟨t, h.le, le_rfl⟩ : ↥(Icc s t)) = x} = 1)
    (ρ : ℝ≥0∞) (hρ : 0 < ρ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n,
      (Mn n).toMeasure {X | R < |X (⟨s, le_rfl, h.le⟩ : ↥(Icc s t))|} ≤ ρ := by
  obtain ⟨c, hc, hcn⟩ := exists_pos_le_of_tendsto_pos _ _ hposn hpos hlim
  have hp' : (4 : ℝ) < p := by exact_mod_cast (show (4 : ℝ≥0) < p by linarith)
  exact m2m_initial_tail_le_uniformly_of_lower_bound z s t β h p hp' μn ζn βn
    hweight hμ.2.1 hζ.2.1 hβ Mn hMn hquartic c hc hcn pins ρ hρ

end GreensCDRP
end
