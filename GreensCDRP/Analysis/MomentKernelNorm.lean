module

public import GreensCDRP.WalshChaos.RhoKNorm
public import GreensCDRP.Analysis.RhoKCoefficient

/-!
# Run 071 item mom_M0: kernel norms as Lp norms

The normalized chaos kernels belong to L² and satisfy explicit seminorm and norm formulas (KN-N).

Origin: Run 071 (drafting), audited in Run 074 (intake audit IMa)
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

/-- The lower-integral norm formula in KN-N, expressed as an Lp seminorm. -/
theorem memLp_eLpNorm_normalized_rhoK (k : ℕ) (s y t x : ℝ) (hst : s < t) :
    MemLp (fun q : Fin k → ℝ × ℝ => rhoK k s y t x q / heat (t - s) (x - y))
      2 volume ∧
    eLpNorm (fun q : Fin k → ℝ × ℝ => rhoK k s y t x q / heat (t - s) (x - y))
      2 volume ^ 2 =
      ENNReal.ofReal (Real.sqrt Real.pi /
        ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2)) *
          (t - s) ^ ((k : ℝ) / 2)) := by
  obtain ⟨hm, hn⟩ := memLp_and_lintegral_normalized_rhoK_sq k s y t x hst
  refine ⟨hm, ?_⟩
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
    (by norm_num) hm.aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] at he
  rw [he]
  convert hn using 1
  congr 1
  funext q
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

/-- The norm of the actual L2 class; the proof of membership does not affect the class. -/
theorem norm_toLp_normalized_rhoK (k : ℕ) (s y t x : ℝ) (hst : s < t)
    (h : MemLp
      (fun q : Fin k → ℝ × ℝ => rhoK k s y t x q / heat (t - s) (x - y)) 2 volume) :
    ‖h.toLp (fun q => rhoK k s y t x q / heat (t - s) (x - y))‖ =
      Real.sqrt (Real.sqrt Real.pi /
        ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) *
          (t - s) ^ ((k : ℝ) / 4) := by
  have hu : 0 ≤ t - s := (sub_pos.mpr hst).le
  have ha := (rhoK_norm_coefficient_pos k).le
  have hs := (memLp_eLpNorm_normalized_rhoK k s y t x hst).2
  have hs' := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (mul_nonneg ha (Real.rpow_nonneg hu _))] at hs'
  rw [Lp.norm_toLp]
  have hn : 0 ≤ (eLpNorm
      (fun q : Fin k → ℝ × ℝ => rhoK k s y t x q / heat (t - s) (x - y))
      2 volume).toReal := ENNReal.toReal_nonneg
  rw [← Real.sqrt_sq hn, hs', Real.sqrt_mul ha]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu]
  congr 1
  ring

end GreensCDRP

end

