module

public import PathLaws.Queues.Basic
public import PathLaws.Polymer.StationaryOneLevel.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

/-!
# Reflection of the one-jump partition integral

Z, `eq:Z`, and H, `QPDpRp`: cancel the exponential reference density,
reflect the half-line, and identify both guarded queue graphs.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal
open PathLaws.Queues

namespace PathLaws.StationaryOCY.QueueLaw

/-- The exponential reference density cancels its normalization, leaving
the integrable one-jump Lebesgue formula; Z, `eq:Z`. -/
theorem partition_lebesgue {β : StationaryOneLevel.PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (x : ℝ) :
    IntegrableOn (fun u => Real.exp
      (β.val * (StationaryOneLevel.hamiltonian M.val x 0 u - u))) (Ioi 0) ∧
    StationaryOneLevel.Z M 0 x 0 = ∫ u in Ioi 0,
      Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val x 0 u - u)) := by
  -- Remove the full cutoff and the zero tilt.
  have hweight (u : ℝ) : StationaryOneLevel.weight β
      (StationaryOneLevel.environment M 0) x 0 StationaryOneLevel.fullCutoff
      (StationaryOneLevel.zeroTilt β) u =
      Real.exp (β.val * StationaryOneLevel.hamiltonian M.val x 0 u) := by
    simp [StationaryOneLevel.weight, StationaryOneLevel.environment,
      StationaryOneLevel.fullCutoff, StationaryOneLevel.zeroTilt]
  have hdensity : Measurable (fun u : ℝ =>
      ENNReal.ofReal (β.val * Real.exp (-β.val * u))) := by fun_prop
  have hcancel (u : ℝ) :
      (ENNReal.ofReal (β.val * Real.exp (-β.val * u))).toReal *
        Real.exp (β.val * StationaryOneLevel.hamiltonian M.val x 0 u) =
      β.val * Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val x 0 u - u)) := by
    rw [ENNReal.toReal_ofReal (mul_nonneg β.property.le (Real.exp_nonneg _)),
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  -- Establish integrability before changing the reference measure.
  have hreference := (StationaryOneLevel.partition_pos_provider M 0 x 0
    StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β)).1.congr
      (Eventually.of_forall hweight)
  simp only [StationaryOneLevel.reference, ↓reduceIte] at hreference
  have hlebesgue := (integrable_withDensity_iff_integrable_smul' hdensity
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hreference
  simp only [smul_eq_mul, hcancel] at hlebesgue
  have hintegrable := hlebesgue.const_mul β.val⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ β.property.ne', one_mul] at hintegrable
  refine ⟨hintegrable, ?_⟩
  -- The reference rate and the prefactor are reciprocal.
  unfold StationaryOneLevel.Z StationaryOneLevel.partition
  simp_rw [hweight]
  simp only [StationaryOneLevel.normalization, Fin.val_zero, Nat.sub_zero, pow_one,
    StationaryOneLevel.reference, ↓reduceIte]
  rw [integral_withDensity_eq_integral_toReal_smul hdensity
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul, hcancel, integral_const_mul, ← mul_assoc,
    inv_mul_cancel₀ β.property.ne', one_mul]

private theorem reflect_half_line (f : ℝ → ℝ) (t : ℝ)
    (hf : IntegrableOn f (Iic t)) :
    IntegrableOn (fun u => f (t - u)) (Ioi 0) ∧
      (∫ x in Iic t, f x) = ∫ u in Ioi 0, f (t - u) := by
  have hemb : MeasurableEmbedding (fun u : ℝ => t - u) := by
    convert ((Homeomorph.neg ℝ).trans (Homeomorph.addRight t)).measurableEmbedding using 1
    funext u
    change t - u = -u + t
    ring
  have hpre : (fun u : ℝ => t - u) ⁻¹' Iio t = Ioi 0 := by
    ext u
    exact sub_lt_self_iff t
  have hchange := (volume.measurePreserving_sub_left t).setIntegral_preimage_emb
    hemb f (Iio t)
  have hi := ((volume.measurePreserving_sub_left t).integrableOn_comp_preimage hemb).mpr
    (hf.mono_set Iio_subset_Iic_self)
  refine ⟨hpre ▸ hi, ?_⟩
  -- A singleton endpoint has zero Lebesgue measure.
  rw [integral_Iic_eq_integral_Iio]
  exact (hpre ▸ hchange).symm

/-- Reflection identifies the guarded workload with the free energy minus
the terminal path; Z, `eq:Z`, and H, `QPDpRp`. -/
theorem reflected_workload {β : StationaryOneLevel.PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (p : QueueInput β)
    (hB : ∀ t, p.val.1 t = -M.val 0 (-t))
    (hY : ∀ t, p.val.2 t = M.val 1 (-t) + t) (t : ℝ) :
    q β p t = StationaryOneLevel.F M 0 (-t) 0 - M.val 1 (-t) := by
  -- Reflect the kernel, separating the terminal endpoint factor.
  have hkernel (u : ℝ) : queueKernel β p.val.1 p.val.2 t (t - u) =
      Real.exp (-β.val * M.val 1 (-t)) *
        Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val (-t) 0 u - u)) := by
    have hneg : -(t - u) = -t + u := by ring
    simp only [queueKernel, increment, hB, hY, hneg,
      StationaryOneLevel.hamiltonian, ↓reduceIte, ← Real.exp_add]
    congr 1
    ring
  have hintegral : queueIntegral β p t =
      Real.exp (-β.val * M.val 1 (-t)) * StationaryOneLevel.Z M 0 (-t) 0 := by
    unfold queueIntegral
    rw [(reflect_half_line _ t (p.property.2 t).1.1).2]
    simp_rw [hkernel]
    rw [integral_const_mul, (partition_lebesgue M (-t)).2]
  -- Positivity is supplied by the actual model domain.
  have hpositive := (StationaryOneLevel.partition_pos_provider M 0 (-t) 0
    StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β)).2
  change 0 < StationaryOneLevel.Z M 0 (-t) 0 at hpositive
  rw [q, hintegral, Real.log_mul (Real.exp_ne_zero _) hpositive.ne', Real.log_exp]
  unfold StationaryOneLevel.F
  field_simp [β.property.ne']
  ring

/-- The two reflected free-energy expressions satisfy both queue graphs,
including the input's integral guards; Z, `eq:Z`, and H, `QPDpRp`. -/
theorem reflected_graphs {β : StationaryOneLevel.PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (B Y R D : PinnedPath)
    (hdom : queue_domain B Y)
    (hB : ∀ t, B t = -M.val 0 (-t))
    (hY : ∀ t, Y t = M.val 1 (-t) + t)
    (hR : ∀ t, R t = -M.val 0 (-t) + M.val 1 (-t) -
      StationaryOneLevel.F M 0 (-t) 0 + StationaryOneLevel.F M 0 0 0)
    (hD : ∀ t, D t = StationaryOneLevel.F M 0 (-t) 0 -
      StationaryOneLevel.F M 0 0 0 + t) :
    is_r β B Y R ∧ is_d β B Y D := by
  let p : QueueInput β := ⟨(B, Y), hdom, queue_integrals_of_domain_provider β B Y hdom⟩
  -- Pinning the reflected arrival also pins the terminal environment.
  have hzero : M.val 1 0 = 0 := by
    have hz := hY 0
    simpa only [Y.property, neg_zero, add_zero] using hz.symm
  have hq (t : ℝ) := reflected_workload M p hB hY t
  refine ⟨⟨p, rfl, ?_⟩, ⟨p, rfl, ?_⟩⟩ <;> intro t
  · rw [hR, r, hq, hq]
    change _ = B t + _ - _
    rw [hB]
    simp only [neg_zero, hzero]
    ring
  · rw [hD, d, hq, hq]
    change _ = Y t + _ - _
    rw [hY]
    simp only [neg_zero, hzero]
    ring

end PathLaws.StationaryOCY.QueueLaw
