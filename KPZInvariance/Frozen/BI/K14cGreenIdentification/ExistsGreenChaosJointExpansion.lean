-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.GreenIdentification

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem exists_greenChaos_joint_expansion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) :
    ∃ (A : ℕ → ℝ × Ω → ℝ) (H : ℝ → Lp ℝ 2 P),
      (∀ n, Measurable[MeasurableSpace.prod inferInstance
        (MeasurableSpace.comap (fun ω h => W h ω) inferInstance)] (A n)) ∧
      (∀ n, ∀ᵐ y : ℝ ∂volume,
        (fun ω => A n (y, ω)) =ᵐ[P] (I n (greenChaosKernel n s T x y) : Ω → ℝ)) ∧
      (∀ (n : ℕ) (m : ℤ), MemLp (A n) 2
        ((volume.restrict (Ico (m : ℝ) (m + 1))).prod P)) ∧
      (∀ (y : ℝ) (ω : Ω), A 0 (y, ω) = GreensCDRP.heat T (x - y)) ∧
      (∀ y : ℝ, (H y : Ω → ℝ) =ᵐ[P] fun ω =>
        GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
          (lt_add_of_pos_right s T.property)) ∧
      (∀ y : ℝ, Summable (fun n => ‖I n (greenChaosKernel n s T x y)‖)) ∧
      (∀ y : ℝ, HasSum (fun n => I n (greenChaosKernel n s T x y)) (H y)) ∧
      (∀ᵐ y : ℝ ∂volume, ∀ᵐ ω ∂P,
        HasSum (fun n => A n (y, ω))
          (GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
            (lt_add_of_pos_right s T.property))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_greenChaos_joint_expansion_provider P W hW Z hZ I hI s T x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
