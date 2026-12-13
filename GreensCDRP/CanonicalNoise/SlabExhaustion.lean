module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
import GreensCDRP.Noise.Isonormal
import GreensCDRP.Noise.SigmaBasic
import GaussianAnalysis.Isonormal.TimeTruncation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Exhaustion of CDRP noise fields

Bounded time windows generate the full noise field, and finite past windows
generate the past field (`sec:setting`, Appendix E white-noise setting; G9 H9).
The L² truncations converge through the white-noise isometry. An almost-everywhere
convergent subsequence gives a measurable limit in the joined field, whose null
augmentation absorbs the difference from the prescribed noise coordinate.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter
open scoped Topology

local notation "PlaneL2" => Lp ℝ 2 (volume : Measure (ℝ × ℝ))

private theorem measurable_noise_of_tendsto
    {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    (P : Measure Ω) (W : PlaneL2 → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hm : nullSigmaAlgebra P ≤ m)
    (f : PlaneL2) (u : ℕ → PlaneL2)
    (hu : ∀ n, Measurable[m] (W (u n))) (hconv : Tendsto u atTop (𝓝 f)) :
    Measurable[m] (W f) := by
  -- Covariance realizes the noise coordinates by a continuous L² isometry.
  obtain ⟨Φ, _, _, hΦ⟩ := exists_isonormal_linearIsometry P W hW
  have hL2 := (Φ.continuous.tendsto f).comp hconv
  have hmeasure : TendstoInMeasure P (fun n => W (u n)) atTop (W f) :=
    (tendstoInMeasure_of_tendsto_Lp hL2).congr (fun n => hΦ (u n)) (hΦ f)
  -- A subsequence has a measurable limsup agreeing almost everywhere with W f.
  obtain ⟨ns, _, hns⟩ := hmeasure.exists_seq_tendsto_ae
  have hlim : Measurable[m]
      (fun ω => limsup (fun n => W (u (ns n)) ω) atTop) :=
    Measurable.limsup (fun n => hu (ns n))
  apply measurable_of_ae_eq_of_nullSigmaAlgebra_le P hm hlim (hW.1 f)
  filter_upwards [hns] with ω hω
  exact hω.limsup_eq.symm

/-- CDRP bounded slabs exhaust the full field, and finite past slabs exhaust
the past field (`sec:setting`, Appendix E white-noise setting; G9 H9). -/
theorem noiseSigma_exhaustion
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : PlaneL2 → Ω → ℝ) (hW : GreensCDRP.IsWhiteNoise P W)
    (S : EReal → EReal → MeasurableSpace Ω)
    (hproper : ∀ (a b : EReal) (hab : a < b),
      S a b = GreensCDRP.noiseSigma P W a b hab)
    (hother : ∀ a b : EReal, ¬ a < b →
      S a b = GreensCDRP.nullSigmaAlgebra P) :
    (⨆ n : ℕ, S (-(n : EReal)) n) =
      GreensCDRP.noiseSigma P W ⊥ ⊤ bot_lt_top ∧
    (⨆ n : ℕ, S (-(n : EReal)) 0) =
      GreensCDRP.noiseSigma P W ⊥ 0 (EReal.bot_lt_coe 0) := by
  -- Each slab, including the degenerate zeroth slab, contains the null field.
  have hnull (a b : EReal) : nullSigmaAlgebra P ≤ S a b := by
    by_cases hab : a < b
    · rw [hproper a b hab]
      exact nullSigmaAlgebra_le_noiseSigma P W a b hab
    · rw [hother a b hab]
  have hpos (n : ℕ) : 0 < ((n + 1 : ℕ) : EReal) := by
    exact_mod_cast Nat.zero_lt_succ n
  constructor
  · apply le_antisymm
    · -- Every bounded slab lies in the full time band.
      refine iSup_le fun n => ?_
      by_cases hn : -(n : EReal) < n
      · rw [hproper _ _ hn]
        exact noiseSigma_mono P W hn bot_lt_top bot_le le_top
      · rw [hother _ _ hn]
        exact nullSigmaAlgebra_le_noiseSigma P W ⊥ ⊤ bot_lt_top
    · have hN : nullSigmaAlgebra P ≤ ⨆ n : ℕ, S (-(n : EReal)) n :=
        (hnull 0 0).trans (by simpa only [Nat.cast_zero, neg_zero] using
          (le_iSup (fun n : ℕ => S (-(n : EReal)) n) 0))
      refine sup_le (iSup₂_le fun f _ => ?_) hN
      rw [← measurable_iff_comap_le]
      -- H6 truncates an arbitrary full-plane test to bounded time windows.
      obtain ⟨u, hu, hconv⟩ := GaussianAnalysis.exists_time_window_truncations f
      apply measurable_noise_of_tendsto P W hW hN f (fun n => u (n + 1))
        ?_ (hconv.comp (tendsto_add_atTop_nat 1))
      intro n
      have hn : -((n + 1 : ℕ) : EReal) < ((n + 1 : ℕ) : EReal) :=
        (EReal.neg_lt_zero.mpr (hpos n)).trans (hpos n)
      have hband : u (n + 1) ∈ timeBandL2
          (-((n + 1 : ℕ) : EReal)) ((n + 1 : ℕ) : EReal) hn := by
        filter_upwards [hu (n + 1)] with z hz hout
        apply hz
        intro hin
        apply hout
        constructor
        · exact EReal.coe_le_coe_iff.mpr hin.1
        · exact EReal.coe_le_coe_iff.mpr hin.2
      have hmeas := measurable_noiseSigma_of_mem_timeBandL2 P W _ _ hn
        (u (n + 1)) hband
      rw [← hproper _ _ hn] at hmeas
      exact hmeas.mono (le_iSup (fun n : ℕ => S (-(n : EReal)) n) (n + 1)) le_rfl
  · apply le_antisymm
    · -- Every finite past slab lies in the full past band.
      refine iSup_le fun n => ?_
      by_cases hn : -(n : EReal) < 0
      · rw [hproper _ _ hn]
        exact noiseSigma_mono P W hn (EReal.bot_lt_coe 0) bot_le le_rfl
      · rw [hother _ _ hn]
        exact nullSigmaAlgebra_le_noiseSigma P W ⊥ 0 (EReal.bot_lt_coe 0)
    · have hN : nullSigmaAlgebra P ≤ ⨆ n : ℕ, S (-(n : EReal)) 0 :=
        (hnull 0 0).trans (by simpa only [Nat.cast_zero, neg_zero] using
          (le_iSup (fun n : ℕ => S (-(n : EReal)) 0) 0))
      refine sup_le (iSup₂_le fun f hf => ?_) hN
      rw [← measurable_iff_comap_le]
      -- Past-band support supplies H6's real-valued past-support premise.
      have hpast : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), 0 < z.1 → f z = 0 := by
        filter_upwards [hf] with z hz hposz
        apply hz
        intro hin
        have hle : z.1 ≤ 0 := by exact_mod_cast hin.2
        exact (not_lt_of_ge hle) hposz
      obtain ⟨u, hu, hconv⟩ := GaussianAnalysis.exists_past_window_truncations f hpast
      apply measurable_noise_of_tendsto P W hW hN f (fun n => u (n + 1))
        ?_ (hconv.comp (tendsto_add_atTop_nat 1))
      intro n
      have hn : -((n + 1 : ℕ) : EReal) < 0 := EReal.neg_lt_zero.mpr (hpos n)
      have hband : u (n + 1) ∈ timeBandL2 (-((n + 1 : ℕ) : EReal)) 0 hn := by
        filter_upwards [hu (n + 1)] with z hz hout
        apply hz
        intro hin
        apply hout
        constructor
        · exact EReal.coe_le_coe_iff.mpr hin.1
        · exact EReal.coe_le_coe_iff.mpr hin.2
      have hmeas := measurable_noiseSigma_of_mem_timeBandL2 P W _ _ hn
        (u (n + 1)) hband
      rw [← hproper _ _ hn] at hmeas
      exact hmeas.mono (le_iSup (fun n : ℕ => S (-(n : EReal)) 0) (n + 1)) le_rfl

end GreensCDRP

end
