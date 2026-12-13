module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import PathLaws.Frozen.Assumptions.PathCentering
import GreensCDRP.Polymer.Provider.P2PCenteredHolderMoment
import GreensCDRP.Polymer.HolderMeasurable
import PathLaws.Brownian.Provider.CenteredBridgeLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! The short centered-cell estimate used in `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- In `prop:KMG`, sufficiently short cells have centered oscillation below ε
with probability at least one half, uniformly on compact parameter boxes. -/
theorem p2p_centered_cell_oscillation
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (T B K ε : ℝ), 1 < T → 1 < B → 0 < K → 0 < ε →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (β a b x y : ℝ) (h : a < b),
        β ∈ Icc (-B) B → a ∈ Icc (-T) T → b ∈ Icc (-T) T →
        x ∈ Icc (-K) K → y ∈ Icc (-K) K → b - a < ρ →
        ∀ Q : PathLaw a b, IsP2PPolymer (Z ω) β a y b x h Q →
        (1 / 2 : ℝ≥0∞) ≤ Q.toMeasure {X | ∀ p q : Icc a b,
          |(PathLaws.centeredPath h X) p - (PathLaws.centeredPath h X) q| < ε} := by
  filter_upwards [p2pPolymer_lintegral_pathHolderSeminorm_centeredPath_le_ae_provider
    Ω P W hW Z hZ] with ω hholder
  intro T B K ε hT hB hK hε
  -- Fix exponent one quarter and bound the endpoint factor on the compact box.
  obtain ⟨C, hC, hbound⟩ := hholder T B (1 / 4) hT hB (by norm_num)
  let M := C * (1 + K ^ (16 : ℝ) + K ^ (16 : ℝ))
  obtain ⟨d, hd, hdM⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.ofReal_ne_top : ENNReal.ofReal M ≠ ∞)
    (show (1 / 2 : ℝ≥0∞) ≠ 0 by norm_num)
  have hdreal : 0 < (d : ℝ) := hd
  -- One mesh ceiling controls every cell in the box.
  let ρ : ℝ := (ε * (d : ℝ)) ^ (1 / 4 : ℝ)⁻¹
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (mul_pos hε hdreal) _
  have hρpow : ρ ^ (1 / 4 : ℝ) = ε * (d : ℝ) :=
    Real.rpow_inv_rpow (mul_pos hε hdreal).le (by norm_num)
  refine ⟨ρ, hρ, ?_⟩
  intro β a b x y h hβ ha hb hx hy hab Q hQ
  have hmoment : (∫⁻ X, pathHolderSeminorm (1 / 4) (centeredPath h X) ∂Q.toMeasure) ≤
      ENNReal.ofReal M := by
    refine (hbound β a y b x h ha hb hβ Q hQ).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hxpow := Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) (by norm_num : (0 : ℝ) ≤ 16)
    have hypow := Real.rpow_le_rpow (abs_nonneg y) (abs_le.mpr hy) (by norm_num : (0 : ℝ) ≤ 16)
    exact add_le_add (add_le_add le_rfl hxpow) hypow
  -- Markov's inequality gives a tail of mass at most one half.
  let F := {X : Path a b | (d : ℝ≥0∞)⁻¹ ≤ pathHolderSeminorm (1 / 4) (centeredPath h X)}
  have hmeas : MeasurableSet F :=
    measurableSet_le measurable_const
      ((measurable_pathHolder a b (1 / 4)).comp (measurable_centeredPath h))
  have htail : Q.toMeasure F ≤ (1 / 2 : ℝ≥0∞) := by
    calc
      Q.toMeasure F ≤ (∫⁻ X, pathHolderSeminorm (1 / 4) (centeredPath h X) ∂Q.toMeasure) /
          (d : ℝ≥0∞)⁻¹ :=
        meas_ge_le_lintegral_div
          (((measurable_pathHolder a b (1 / 4)).comp (measurable_centeredPath h)).aemeasurable)
          (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
          (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hd.ne'))
      _ ≤ ENNReal.ofReal M / (d : ℝ≥0∞)⁻¹ := ENNReal.div_le_div_right hmoment _
      _ ≤ 1 / 2 := by
        rw [div_eq_mul_inv, inv_inv, mul_comm]
        exact hdM.le
  -- Any increment at least ε forces the centered seminorm into that tail.
  have hsmall : Fᶜ ⊆ {X : Path a b | ∀ p q : Icc a b,
      |(centeredPath h X) p - (centeredPath h X) q| < ε} := by
    intro X hX p q
    by_contra hlarge
    have hlarge' : ε ≤ |(centeredPath h X) p - (centeredPath h X) q| := not_lt.mp hlarge
    have hpq : p ≠ q := by
      intro heq
      subst q
      have hz : ε ≤ 0 := by simpa only [sub_self, abs_zero] using hlarge'
      exact (not_le.mpr hε) hz
    have hdist : 0 < |p.1 - q.1| := abs_pos.mpr (sub_ne_zero.mpr
      (fun heq => hpq (Subtype.ext heq)))
    have hdenom : 0 < |p.1 - q.1| ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hdist _
    have hdistab : |p.1 - q.1| ≤ b - a := abs_le.mpr ⟨by linarith [p.2.1, q.2.2],
      by linarith [p.2.2, q.2.1]⟩
    have hshort : |p.1 - q.1| ^ (1 / 4 : ℝ) ≤ ε * (d : ℝ) := by
      rw [← hρpow]
      exact Real.rpow_le_rpow (abs_nonneg _) (hdistab.trans hab.le) (by norm_num)
    have hratio : (d : ℝ)⁻¹ ≤
        |(centeredPath h X) p - (centeredPath h X) q| / |p.1 - q.1| ^ (1 / 4 : ℝ) := by
      apply (le_div_iff₀ hdenom).2
      calc
        (d : ℝ)⁻¹ * |p.1 - q.1| ^ (1 / 4 : ℝ) ≤ (d : ℝ)⁻¹ * (ε * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hshort (inv_nonneg.mpr hdreal.le)
        _ = ε := by field_simp [hdreal.ne']
        _ ≤ _ := hlarge'
    apply hX
    calc
      (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((d : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hdreal, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (|(centeredPath h X) p - (centeredPath h X) q| /
          |p.1 - q.1| ^ (1 / 4 : ℝ)) := ENNReal.ofReal_le_ofReal hratio
      _ ≤ pathHolderSeminorm (1 / 4) (centeredPath h X) :=
        le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq le_rfl))
  -- The complement of the tail is contained in the required open oscillation event.
  calc
    (1 / 2 : ℝ≥0∞) = 1 - (1 / 2 : ℝ≥0∞) := by norm_num
    _ ≤ 1 - Q.toMeasure F := tsub_le_tsub_left htail 1
    _ = Q.toMeasure Fᶜ := (prob_compl_eq_one_sub hmeas).symm
    _ ≤ Q.toMeasure _ := measure_mono hsmall

end GreensCDRP

end
