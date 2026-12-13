module

public import GreensCDRP.Polymer.Provider.P2PHolderMoment
public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import GreensCDRP.Polymer.HolderMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# CDRP Hölder paths and endpoints

The support consequence of the moment estimate in `prop:polyexist(ii)`.
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `prop:polyexist(ii)`. Every characterized point-to-point law has Hölder paths and the prescribed endpoints. -/
theorem isP2PPolymer_holder_endpoints_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s y t x η : ℝ) (h : s < t), η ∈ Ioo 0 (1 / 2) →
      ∀ Q : PathLaw s t,
        IsP2PPolymer (Z ω) β s y t x h Q → Q.toMeasure {X | pathHolderSeminorm η X < ∞} = 1 ∧
        Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
        Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1 := by
  -- Intersect the simultaneous moment and endpoint events.
  filter_upwards [p2pPolymer_lintegral_pathHolderSeminorm_le_ae_provider Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ] with ω hm hp
  intro β s y t x η h hη Q hQ
  -- Choose a window containing the parameters and the exact positive duration gap.
  let T : ℝ := |s| + |t| + 2
  let B : ℝ := |β| + 2
  have hT : 1 < T := by dsimp [T]; linarith [abs_nonneg s, abs_nonneg t]
  have hB : 1 < B := by dsimp [B]; linarith [abs_nonneg β]
  have hs : s ∈ Icc (-T) T := by
    constructor <;> dsimp [T] <;> linarith [le_abs_self s, neg_abs_le s, abs_nonneg t]
  have ht : t ∈ Icc (-T) T := by
    constructor <;> dsimp [T] <;> linarith [le_abs_self t, neg_abs_le t, abs_nonneg s]
  have hβ : β ∈ Icc (-B) B := by
    constructor <;> dsimp [B] <;> linarith [le_abs_self β, neg_abs_le β]
  obtain ⟨K, _hK, hbound⟩ := hm T B η (1 / 2) (t - s) hT hB hη
    (by constructor <;> norm_num) (sub_pos.mpr h)
  -- A finite integral of the measurable seminorm gives finiteness almost everywhere.
  have hfinite : (∫⁻ X, pathHolderSeminorm η X ∂Q.toMeasure) < ∞ :=
    (hbound β s y t x h hs ht hβ le_rfl Q hQ).trans_lt ENNReal.ofReal_lt_top
  have hae : ∀ᵐ X ∂Q.toMeasure, pathHolderSeminorm η X < ∞ :=
    ae_lt_top (measurable_pathHolder s t η) hfinite.ne
  have hmass : Q.toMeasure {X | pathHolderSeminorm η X < ∞} = 1 :=
    (ae_iff_prob_eq_one ((measurable_pathHolder s t η).lt measurable_const)).mp hae
  -- Append the two prescribed endpoint probabilities on the same environment event.
  exact ⟨hmass, hp β s y t x h Q hQ⟩

end GreensCDRP
