module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBase
public import GreensCDRP.CanonicalNoise.SlabTransport
public import GreensCDRP.CanonicalNoise.SlabExhaustion
public import GreensCDRP.Noise.BandIndep

/-!
# The Appendix E white-noise base

Construct the base of `app:RDS` from preserving time shifts. Proper slabs are
CDRP noise fields; degenerate and reversed slabs contain just the ambient null
field. Exact transport and the two exhaustions supply the remaining base laws.
-/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

local notation "PlaneL2" => Lp ℝ 2 (volume : Measure (ℝ × ℝ))

/-- Construct the Appendix E base (`app:RDS`) with the prescribed null-field
convention for every nonproper slab (G9 H10). -/
theorem exists_whiteNoiseBase_of_timeShifts
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : PlaneL2 → Ω → ℝ) (hW : GreensCDRP.IsWhiteNoise P W)
    (θ : ℝ → Ω ≃ᵐ Ω)
    (hzero : ∀ ω, θ 0 ω = ω)
    (hadd : ∀ u v ω, θ (u + v) ω = θ u (θ v ω))
    (hpres : ∀ u, MeasurePreserving (θ u) P P)
    (hcov : ∀ (u : ℝ) (f g : PlaneL2),
      (g : ℝ × ℝ → ℝ) =ᵐ[volume]
        GreensCDRP.shiftFun (-u) 0 f →
      (fun ω => W f (θ u ω)) =ᵐ[P] W g) :
    ∃ B : KPZErgodicity.AppendixE.WhiteNoiseBase P,
      (∀ u ω, B.theta u ω = θ u ω) ∧
      (∀ (a b : EReal) (hab : a < b),
        B.slab a b = GreensCDRP.noiseSigma P W a b hab) ∧
      (∀ a b : EReal, ¬ a < b →
        B.slab a b = GreensCDRP.nullSigmaAlgebra P) := by
  classical
  -- Totalize the slabs with the draft's endpoint convention.
  let S : EReal → EReal → MeasurableSpace Ω := fun a b =>
    if hab : a < b then GreensCDRP.noiseSigma P W a b hab
    else GreensCDRP.nullSigmaAlgebra P
  have hproper (a b : EReal) (hab : a < b) :
      S a b = GreensCDRP.noiseSigma P W a b hab := dite_eq_left hab
  have hother (a b : EReal) (hab : ¬ a < b) :
      S a b = GreensCDRP.nullSigmaAlgebra P := dite_eq_right hab
  have hnull (a b : EReal) : GreensCDRP.nullSigmaAlgebra P ≤ S a b := by
    by_cases hab : a < b
    · rw [hproper a b hab]
      exact GreensCDRP.nullSigmaAlgebra_le_noiseSigma P W a b hab
    · rw [hother a b hab]
  -- Every slab is ambient measurable and contains all ambient null events.
  have hle (a b : EReal) : S a b ≤ ‹MeasurableSpace Ω› := by
    by_cases hab : a < b
    · rw [hproper a b hab]
      exact GreensCDRP.noiseSigma_le P W hW.1 a b hab
    · rw [hother a b hab]
      exact MeasurableSpace.generateFrom_le fun A hA => hA.1
  have hmono (a b c d : EReal) (hac : a ≤ c) (hdb : d ≤ b) :
      S c d ≤ S a b := by
    by_cases hcd : c < d
    · have hab : a < b := hac.trans_lt (hcd.trans_le hdb)
      rw [hproper c d hcd, hproper a b hab]
      exact GreensCDRP.noiseSigma_mono P W hcd hab hac hdb
    · rw [hother c d hcd]
      exact hnull a b
  -- Finite time translation preserves properness, including infinite endpoints.
  have hshift (t : ℝ) (a b : EReal) :
      MeasurableSpace.comap (θ t) (S a b) = S (a + t) (b + t) := by
    by_cases hab : a < b
    · have habt := EReal.add_lt_add_right_coe hab t
      rw [hproper a b hab, hproper _ _ habt]
      exact GreensCDRP.noiseSigma_comap_timeShift P W hW.1
        (θ t) (hpres t) t (hcov t) a b hab habt
    · have habt : ¬ a + (t : EReal) < b + (t : EReal) :=
        by
          simpa only [add_comm] using
            (not_lt_of_ge (add_le_add_right (le_of_not_gt hab) (t : EReal)))
      rw [hother a b hab, hother _ _ habt]
      exact GreensCDRP.nullSigmaAlgebra_comap P (θ t) (hpres t)
  -- Adjacent proper bands are independent; H9 gives both exhaustions.
  have hind (t : ℝ) : Indep (S ⊥ t) (S t ⊤) P := by
    rw [hproper _ _ (EReal.bot_lt_coe t), hproper _ _ (EReal.coe_lt_top t)]
    exact GreensCDRP.indep_noiseSigma_noiseSigma_top P W hW ⊥ t (EReal.bot_lt_coe t)
  have hexhaust := GreensCDRP.noiseSigma_exhaustion P W hW S hproper hother
  let B : AppendixE.WhiteNoiseBase P := {
    theta := fun t ω => θ t ω
    theta_zero := hzero
    theta_add := hadd
    measure_preserving := hpres
    slab := S
    slab_le := hle
    slab_null := by
      intro a b A _ hA hPA
      exact hnull a b A (MeasurableSpace.measurableSet_generateFrom ⟨hA, hPA⟩)
    slab_mono := hmono
    slab_shift := hshift
    independent := hind
    noise_exhaustion := hexhaust.1.trans (hproper ⊥ ⊤ bot_lt_top).symm
    past_exhaustion := hexhaust.2.trans (hproper ⊥ 0 (EReal.bot_lt_coe 0)).symm }
  exact ⟨B, fun _ _ => rfl, hproper, hother⟩

end KPZErgodicity

end
