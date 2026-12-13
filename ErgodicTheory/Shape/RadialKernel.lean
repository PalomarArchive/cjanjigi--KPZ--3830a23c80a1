module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Exact radial-power integrals for the independent lattice input to `lm:Bus54`. -/

@[expose] public section

open MeasureTheory Set

namespace ErgodicTheory.Shape

/-- The radial power on a punctured ball is integrable and has the exact polar-coordinate
integral used in the oscillation estimate for `lm:Bus54`. -/
theorem radial_power_integral
    (d : ℕ) (hd : 0 < d) (b R : ℝ)
    (hb : -(d : ℝ) < b) (hR : 0 < R) :
    IntegrableOn (fun x : Fin d → ℝ => ‖x‖ ^ b)
      (Metric.ball 0 R \ {0}) volume ∧
    (∫ x : Fin d → ℝ in Metric.ball 0 R \ {0}, ‖x‖ ^ b) =
      (d : ℝ) * (volume : Measure (Fin d → ℝ)).real
        (Metric.ball 0 1) / ((d : ℝ) + b) * R ^ ((d : ℝ) + b) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdim : Module.finrank ℝ (Fin d → ℝ) = d := by simp
  have hexp : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hp : -1 < (d : ℝ) - 1 + b := by linarith
  have hadd : (d : ℝ) - 1 + b + 1 = (d : ℝ) + b := by ring
  -- Combine the radial Jacobian and the power on the positive ray.
  have hpower (y : ℝ) (hy : y ∈ Ioo 0 R) :
      y ^ (d - 1) • y ^ b = y ^ ((d : ℝ) - 1 + b) := by
    rw [smul_eq_mul, ← Real.rpow_natCast, hexp, ← Real.rpow_add hy.1]
  have hi : IntegrableOn (fun y : ℝ => y ^ (d - 1) • y ^ b) (Ioo 0 R) := by
    apply ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 hp).congr_fun
    · intro y hy
      exact (hpower y hy).symm
    · exact measurableSet_Ioo
  -- Polar coordinates give integrability in the ball; its puncture is null.
  have hib : IntegrableOn (fun x : Fin d → ℝ => ‖x‖ ^ b) (Metric.ball 0 R) := by
    apply (integrableOn_fun_norm_addHaar (E := Fin d → ℝ) volume (f := fun y : ℝ => y ^ b) (r := R)).2
    simpa only [hdim] using hi
  have hpuncture : (volume : Measure (Fin d → ℝ)).restrict
      (Metric.ball 0 R \ {0}) = volume.restrict (Metric.ball 0 R) :=
    Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton 0))
  constructor
  · unfold IntegrableOn
    rw [hpuncture]
    exact hib
  -- Apply the polar integral formula to the radially truncated power.
  have hpolar := integral_fun_norm_addHaar (volume : Measure (Fin d → ℝ))
    ((Iio R).indicator (fun y : ℝ => y ^ b))
  have hleft : (fun x : Fin d → ℝ => (Iio R).indicator (fun y : ℝ => y ^ b) ‖x‖) =
      (Metric.ball 0 R).indicator (fun x => ‖x‖ ^ b) := by
    ext x
    simp only [indicator, mem_Iio, Metric.mem_ball, dist_zero_right]
  have hright : (fun y : ℝ => y ^ (d - 1) • (Iio R).indicator (fun z : ℝ => z ^ b) y) =
      (Iio R).indicator (fun y : ℝ => y ^ (d - 1) • y ^ b) := by
    ext y
    by_cases hy : y < R <;> simp [hy]
  rw [hleft, integral_indicator measurableSet_ball, hdim, hright,
    integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio] at hpolar
  have hinter : Iio R ∩ Ioi (0 : ℝ) = Ioo 0 R := by ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
  rw [hinter, setIntegral_congr_fun measurableSet_Ioo hpower] at hpolar
  -- Evaluate the remaining one-dimensional power integral.
  have hone : (∫ y : ℝ in Ioo 0 R, y ^ ((d : ℝ) - 1 + b)) =
      R ^ ((d : ℝ) + b) / ((d : ℝ) + b) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl hp), hadd, Real.zero_rpow (by linarith : (d : ℝ) + b ≠ 0), sub_zero]
  rw [hone] at hpolar
  change (∫ x, ‖x‖ ^ b ∂volume.restrict (Metric.ball 0 R \ {0})) = _
  rw [hpuncture, hpolar]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

/-- Translation preserves both integrability and the exact radial-power integral
on the same punctured ball; independent lattice input to `lm:Bus54`. -/
theorem translated_radial_power_integral
    (d : ℕ) (hd : 0 < d) (x : Fin d → ℝ) (b R : ℝ)
    (hb : -(d : ℝ) < b) (hR : 0 < R) :
    IntegrableOn (fun z => ‖z - x‖ ^ b) (Metric.ball x R \ {x}) volume ∧
    (∫ z in Metric.ball x R \ {x}, ‖z - x‖ ^ b) =
      (d : ℝ) * (volume : Measure (Fin d → ℝ)).real (Metric.ball 0 1) /
        ((d : ℝ) + b) * R ^ ((d : ℝ) + b) := by
  have hrad := radial_power_integral d hd b R hb hR
  have hpre : (fun z : Fin d → ℝ => z - x) ⁻¹' (Metric.ball 0 R \ {0}) =
      Metric.ball x R \ {x} := by
    ext z
    simp only [mem_preimage, mem_sdiff, Metric.mem_ball, dist_eq_norm,
      mem_singleton_iff, sub_eq_zero, sub_zero]
  constructor
  · simpa only [hpre, Function.comp_def] using
      ((measurePreserving_sub_right volume x).integrableOn_comp_preimage
        (Homeomorph.subRight x).measurableEmbedding).mpr hrad.1
  · have ht := (measurePreserving_sub_right volume x).setIntegral_preimage_emb
      (Homeomorph.subRight x).measurableEmbedding
      (fun z : Fin d → ℝ => ‖z‖ ^ b) (Metric.ball 0 R \ {0})
    rw [hpre] at ht
    exact ht.trans hrad.2

end ErgodicTheory.Shape
