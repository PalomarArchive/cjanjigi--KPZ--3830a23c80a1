module

public import ErgodicTheory.Shape.RayOscillation

/-! Hölder estimates and a local modulus for the independent lattice input to `lm:Bus54`. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Topology Pointwise

noncomputable section

namespace ErgodicTheory.Shape

/-- The scaled gradient power is integrable on every compact set, as required
for the local oscillation argument in the independent lattice input to `lm:Bus54`. -/
theorem integrableOn_scaled_gradient_rpow {d : ℕ} (g : Lattice d → ℝ)
    (n : ℕ+) (q : ℝ) (hq : 0 ≤ q) {S : Set (Point d)} (hS : IsCompact S) :
    IntegrableOn (fun v => ‖gradient g ((n : ℝ) • v)‖ ^ q) S volume := by
  have hc : Continuous (fun v : Point d => (n : ℝ) • v) :=
    continuous_id.const_smul (n : ℝ)
  -- Only finitely many lattice cubes meet the scaled compact set.
  obtain ⟨C, _, hC⟩ := gradient_boundedOn_compact g (hS.image hc)
  have hm : Measurable (fun v : Point d => ‖gradient g ((n : ℝ) • v)‖ ^ q) :=
    (((measurable_gradient g).comp hc.measurable).norm).pow_const q
  apply Measure.integrableOn_of_bounded hS.measure_lt_top.ne hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS.measurableSet] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hC _ ⟨v, hv, rfl⟩) hq

/-- The singular kernel raised to the Hölder conjugate power is integrable;
independent lattice input to `lm:Bus54`. -/
theorem integrableOn_holder_kernel (d : ℕ) (hd : 0 < d)
    (q : ℝ) (hq : (d : ℝ) < q) (x : Point d) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun z : Point d =>
      ‖z - x‖ ^ ((1 - (d : ℝ)) * (q / (q - 1))))
      (ball x r \ {x}) volume := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < q := lt_of_le_of_lt hd1 hq
  -- The strict inequality q > d puts the kernel power above -d.
  have hb : -(d : ℝ) < (1 - (d : ℝ)) * (q / (q - 1)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < q - 1)]
    nlinarith only [hq]
  exact (translated_radial_power_integral d hd x _ r hb hr).1

/-- Hölder separates the gradient energy from the singular radial kernel in the independent lattice input to `lm:Bus54`. -/
theorem gradient_kernel_holder (d : ℕ) (hd : 0 < d)
    (q : ℝ) (hq : (d : ℝ) < q) (g : Lattice d → ℝ)
    (x : Point d) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun z => ‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ)))
      (ball x r \ {x}) volume ∧
    IntegrableOn (fun z => ‖gradient g z‖ ^ q) (ball x r) volume ∧
    (∫ z in ball x r \ {x}, ‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ))) ≤
      (∫ z in ball x r, ‖gradient g z‖ ^ q) ^ (1 / q) *
      ((d : ℝ) * (volume : Measure (Point d)).real (ball 0 1) /
        ((d : ℝ) + (1 - (d : ℝ)) * (q / (q - 1))) *
        r ^ ((d : ℝ) + (1 - (d : ℝ)) * (q / (q - 1)))) ^
          (1 / (q / (q - 1))) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < q := lt_of_le_of_lt hd1 hq
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hi : IntegrableOn (fun z => ‖gradient g z‖ ^ q) (ball x r) volume := by
    have ht := integrableOn_scaled_gradient_rpow g 1 q hq0.le (isCompact_closedBall x r)
    simpa only [PNat.one_coe, Nat.cast_one, one_smul] using ht.mono_set ball_subset_closedBall
  refine ⟨integrableOn_gradient_kernel d hd g x r hr, hi, ?_⟩
  let p : ℝ := q / (q - 1)
  have hp : 0 < p := div_pos hq0 (sub_pos.mpr hq1)
  have hb : -(d : ℝ) < (1 - (d : ℝ)) * p := by
    dsimp [p]
    rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hq1)]
    nlinarith only [hq]
  have hrad : (∫ z in ball x r \ {x}, ‖z - x‖ ^ ((1 - (d : ℝ)) * p)) =
      (d : ℝ) * (volume : Measure (Point d)).real (ball 0 1) /
        ((d : ℝ) + (1 - (d : ℝ)) * p) *
        r ^ ((d : ℝ) + (1 - (d : ℝ)) * p) :=
    (translated_radial_power_integral d hd x _ r hb hr).2
  -- The first Hölder factor is bounded on the ball.
  have : IsFiniteMeasure (volume.restrict (ball x r \ {x})) :=
    isFiniteMeasure_restrict.mpr
      (ne_of_lt ((measure_mono (μ := volume)
        (show ball x r \ {x} ⊆ ball x r from fun _ hz => hz.1)).trans_lt
        (measure_ball_lt_top (μ := volume))))
  obtain ⟨C, _, hC⟩ := gradient_boundedOn_compact g (isCompact_closedBall x r)
  have hfg : MemLp (fun z => ‖gradient g z‖) (ENNReal.ofReal q)
      (volume.restrict (ball x r \ {x})) := by
    apply MemLp.of_bound (C := C)
      (measurable_gradient g).norm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton x))]
      with z hz
    rw [norm_norm]
    exact hC z (ball_subset_closedBall hz.1)
  -- The second Hölder factor has the integrable conjugate radial power.
  have hmk : AEStronglyMeasurable (fun z : Point d => ‖z - x‖ ^ (1 - (d : ℝ)))
      (volume.restrict (ball x r \ {x})) :=
    (((continuous_id.sub continuous_const).norm.measurable).pow_const _).aestronglyMeasurable.restrict
  have hfk : MemLp (fun z : Point d => ‖z - x‖ ^ (1 - (d : ℝ)))
      (ENNReal.ofReal p) (volume.restrict (ball x r \ {x})) := by
    apply (integrable_norm_rpow_iff hmk (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
      using (show IntegrableOn (fun z : Point d => ‖z - x‖ ^ ((1 - (d : ℝ)) * p))
        (ball x r \ {x}) volume from integrableOn_holder_kernel d hd q hq x r hr)
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.HolderConjugate.conjExponent hq1)
    (Filter.Eventually.of_forall (fun z : Point d => norm_nonneg (gradient g z)))
    (Filter.Eventually.of_forall (fun z : Point d => Real.rpow_nonneg (norm_nonneg (z - x)) _))
    hfg hfk
  have hkpow : (∫ z in ball x r \ {x}, (‖z - x‖ ^ (1 - (d : ℝ))) ^ p) =
      (∫ z in ball x r \ {x}, ‖z - x‖ ^ ((1 - (d : ℝ)) * p)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => (Real.rpow_mul (norm_nonneg _) _ _).symm
  change _ ≤ _ * (_ ^ (1 / p))
  rw [← hrad, ← hkpow]
  apply hhold.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (integral_nonneg
    (fun z => Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)) _)
  apply Real.rpow_le_rpow (integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)) _
    (by positivity : 0 ≤ 1 / q)
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun z => Real.rpow_nonneg (norm_nonneg _) _))
    (Filter.Eventually.of_forall (fun _ hz => hz.1))

/-- The ray estimate and Hölder give the local mean oscillation bound with its
radius power; independent lattice input to `lm:Bus54`. -/
theorem interpolation_mean_holder (d : ℕ) (hd : 0 < d)
    (q : ℝ) (hq : (d : ℝ) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Lattice d → ℝ) (x : Point d)
      (r : ℝ), 0 < r →
      IntegrableOn (fun z => |multilinearInterpolation g x - multilinearInterpolation g z|) (ball x r) volume ∧
      IntegrableOn (fun z => ‖gradient g z‖ ^ q) (ball x r) volume ∧
      ((volume : Measure (Point d)).real (ball x r))⁻¹ *
        (∫ z in ball x r, |multilinearInterpolation g x - multilinearInterpolation g z|) ≤
      C * r ^ (1 - (d : ℝ) / q) *
        (∫ z in ball x r, ‖gradient g z‖ ^ q) ^ (1 / q) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < q := lt_of_le_of_lt hd1 hq
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  let p : ℝ := q / (q - 1)
  let b : ℝ := (d : ℝ) + (1 - (d : ℝ)) * p
  let A : ℝ := (d : ℝ) * (volume : Measure (Point d)).real (ball 0 1) / b
  have hb : 0 < b := by
    dsimp [b, p]
    have ht : -(d : ℝ) < (1 - (d : ℝ)) * (q / (q - 1)) := by
      rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hq1)]
      nlinarith only [hq]
    linarith only [ht]
  have hV : 0 < (volume : Measure (Point d)).real (ball 0 1) :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume (0 : Point d) zero_lt_one))
      measure_ball_ne_top
  have hA : 0 < A := div_pos (mul_pos (Nat.cast_pos.mpr hd) hV) hb
  obtain ⟨K, hK, hray⟩ := interpolation_ray_estimate d hd
  refine ⟨K * A ^ (1 / p), mul_pos hK (Real.rpow_pos_of_pos hA _), ?_⟩
  intro g x r hr
  have hholder := gradient_kernel_holder d hd q hq g x r hr
  refine ⟨(hray g x r hr).1, hholder.2.1, ?_⟩
  have hpow : (A * r ^ b) ^ (1 / p) = A ^ (1 / p) * r ^ (1 - (d : ℝ) / q) := by
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    congr 2
    dsimp [b, p]
    field_simp [div_eq_mul_inv, hq0.ne', (sub_pos.mpr hq1).ne']
    ring
  calc
    _ ≤ K * ∫ z in ball x r \ {x}, ‖gradient g z‖ * ‖z - x‖ ^ (1 - (d : ℝ)) :=
      (hray g x r hr).2.2
    _ ≤ K * ((∫ z in ball x r, ‖gradient g z‖ ^ q) ^ (1 / q) *
        (A * r ^ b) ^ (1 / p)) :=
      mul_le_mul_of_nonneg_left hholder.2.2 hK.le
    _ = _ := by rw [hpow]; ring

/-- Comparing the two ball averages turns the mean oscillation estimate into a
pointwise estimate; independent lattice input to `lm:Bus54`. -/
theorem interpolation_compact_modulus (d : ℕ) (hd : 0 < d)
    (q : ℝ) (hq : (d : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : Lattice d → ℝ)
      (S : Set (Point d)), IsCompact S → ∀ (x y : Point d) (s : ℝ),
      0 < s → ‖x - y‖ ≤ s → ball x s ⊆ S → ball y (2 * s) ⊆ S →
      IntegrableOn (fun z => ‖gradient g z‖ ^ q) S volume ∧
      |multilinearInterpolation g x - multilinearInterpolation g y| ≤ K * s ^ (1 - (d : ℝ) / q) *
        (∫ z in S, ‖gradient g z‖ ^ q) ^ (1 / q) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hq0 : 0 < q := lt_trans (Nat.cast_pos.mpr hd) hq
  obtain ⟨C, hC, hmean⟩ := interpolation_mean_holder d hd q hq
  let a : ℝ := 1 - (d : ℝ) / q
  refine ⟨C * (1 + (2 : ℝ) ^ d * (2 : ℝ) ^ a),
    mul_pos hC (by positivity), ?_⟩
  intro g S hS x y s hs hxy hxS hyS
  have henergy : IntegrableOn (fun z => ‖gradient g z‖ ^ q) S volume := by
    simpa only [PNat.one_coe, Nat.cast_one, one_smul] using
      integrableOn_scaled_gradient_rpow g 1 q hq0.le hS
  refine ⟨henergy, ?_⟩
  let V : ℝ := (volume : Measure (Point d)).real (ball x s)
  let W : ℝ := (volume : Measure (Point d)).real (ball y (2 * s))
  let E : ℝ := (∫ z in S, ‖gradient g z‖ ^ q) ^ (1 / q)
  have hV : 0 < V := ENNReal.toReal_pos
    (ne_of_gt (measure_ball_pos volume x hs)) measure_ball_ne_top
  have hratio : W = (2 : ℝ) ^ d * V := by
    have hdim : Module.finrank ℝ (Point d) = d := by simp [Point]
    dsimp [W, V, Measure.real]
    rw [Measure.addHaar_ball_of_pos volume y (by positivity),
      Measure.addHaar_ball_of_pos volume x hs, hdim, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le d),
      ENNReal.toReal_ofReal (pow_nonneg (by positivity : 0 ≤ 2 * s) d), mul_pow]
    ring
  have hballs : ball x s ⊆ ball y (2 * s) := by
    intro z hz
    have hz' : dist z x < s := hz
    have hxy' : dist x y ≤ s := by simpa only [dist_eq_norm] using hxy
    exact (dist_triangle z x y).trans_lt (by linarith only [hz', hxy'])
  have hi := integrableOn_interp_oscillation g x s
  have hj := integrableOn_interp_oscillation g y (2 * s)
  have hj' := hj.mono_set hballs
  -- Integrate the triangle inequality against the first ball.
  have htri : V * |multilinearInterpolation g x - multilinearInterpolation g y| ≤
      (∫ z in ball x s, |multilinearInterpolation g x - multilinearInterpolation g z|) +
      (∫ z in ball x s, |multilinearInterpolation g y - multilinearInterpolation g z|) := by
    have ht := integral_mono
      (show IntegrableOn (fun _ : Point d => |multilinearInterpolation g x - multilinearInterpolation g y|) (ball x s) volume
        from integrableOn_const measure_ball_ne_top)
      (hi.add hj') (fun z => by
        change |multilinearInterpolation g x - multilinearInterpolation g y| ≤ |multilinearInterpolation g x - multilinearInterpolation g z| + |multilinearInterpolation g y - multilinearInterpolation g z|
        simpa only [abs_sub_comm (multilinearInterpolation g z) (multilinearInterpolation g y)] using
          abs_sub_le (multilinearInterpolation g x) (multilinearInterpolation g z) (multilinearInterpolation g y))
    simp only [Pi.add_apply, integral_add hi hj', integral_const, Measure.real,
      Measure.restrict_apply_univ, smul_eq_mul] at ht
    exact ht
  have hsecond : (∫ z in ball x s, |multilinearInterpolation g y - multilinearInterpolation g z|) ≤
      (∫ z in ball y (2 * s), |multilinearInterpolation g y - multilinearInterpolation g z|) :=
    setIntegral_mono_set hj (Filter.Eventually.of_forall fun z => abs_nonneg _)
      (Filter.Eventually.of_forall fun _ hz => hballs hz)
  have henergy_bound (z : Point d) (t : ℝ) (hsub : ball z t ⊆ S) :
      (∫ v in ball z t, ‖gradient g v‖ ^ q) ^ (1 / q) ≤ E := by
    apply Real.rpow_le_rpow (integral_nonneg fun v => Real.rpow_nonneg (norm_nonneg _) _) _
      (by positivity : 0 ≤ 1 / q)
    exact setIntegral_mono_set henergy
      (Filter.Eventually.of_forall fun v => Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall fun _ hv => hsub hv)
  have hmx : V⁻¹ * (∫ z in ball x s, |multilinearInterpolation g x - multilinearInterpolation g z|) ≤
      C * s ^ a * E := (hmean g x s hs).2.2.trans
        (mul_le_mul_of_nonneg_left (henergy_bound x s hxS) (by positivity))
  have hmy : W⁻¹ * (∫ z in ball y (2 * s), |multilinearInterpolation g y - multilinearInterpolation g z|) ≤
      C * (2 * s) ^ a * E := (hmean g y (2 * s) (by positivity)).2.2.trans
        (mul_le_mul_of_nonneg_left (henergy_bound y (2 * s) hyS) (by positivity))
  have hcoeff : V⁻¹ = (2 : ℝ) ^ d * W⁻¹ := by
    rw [hratio, mul_inv_rev]
    field_simp
  calc
    |multilinearInterpolation g x - multilinearInterpolation g y| = V⁻¹ * (V * |multilinearInterpolation g x - multilinearInterpolation g y|) := by
      rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
    _ ≤ V⁻¹ * ((∫ z in ball x s, |multilinearInterpolation g x - multilinearInterpolation g z|) +
        (∫ z in ball y (2 * s), |multilinearInterpolation g y - multilinearInterpolation g z|)) :=
      mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hsecond)) (inv_nonneg.mpr hV.le)
    _ = V⁻¹ * (∫ z in ball x s, |multilinearInterpolation g x - multilinearInterpolation g z|) +
        (2 : ℝ) ^ d * (W⁻¹ * (∫ z in ball y (2 * s), |multilinearInterpolation g y - multilinearInterpolation g z|)) := by
      rw [mul_add, ← mul_assoc, ← hcoeff]
    _ ≤ C * s ^ a * E + (2 : ℝ) ^ d * (C * (2 * s) ^ a * E) :=
      add_le_add hmx (mul_le_mul_of_nonneg_left hmy (by positivity))
    _ = _ := by rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) hs.le]; ring

/-- Scaled multilinear interpolants have the common local Hölder modulus used
in the independent lattice input to `lm:Bus54`. -/
theorem scaled_interpolation_modulus
    (d : ℕ) (hd : 0 < d) (q : ℝ) (hq : (d : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : Lattice d → ℝ) (n : ℕ+)
      (R : ℝ), 0 < R → ∀ x ∈ box d R, ∀ y ∈ box d R,
      ‖x - y‖ ≤ 1 →
      IntegrableOn (fun v => ‖gradient g ((n : ℝ) • v)‖ ^ q)
        (box d (R + 2)) volume ∧
      |scaledInterpolation g n x - scaledInterpolation g n y| ≤
        K * ‖x - y‖ ^ (1 - (d : ℝ) / q) *
          (∫ v in box d (R + 2), ‖gradient g ((n : ℝ) • v)‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := lt_trans (Nat.cast_pos.mpr hd) hq
  have ha : 0 < 1 - (d : ℝ) / q := by
    rw [sub_pos, div_lt_one hq0]
    exact hq
  obtain ⟨K, hK, hmod⟩ := interpolation_compact_modulus d hd q hq
  refine ⟨K, hK, ?_⟩
  intro g n R _hR x hx y hy hxy
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hcompact : IsCompact (box d (R + 2)) := isCompact_Icc
  have hi := integrableOn_scaled_gradient_rpow g n q hq0.le hcompact
  refine ⟨hi, ?_⟩
  by_cases heq : x = y
  · subst y
    simp only [sub_self, abs_zero, norm_zero, Real.zero_rpow ha.ne', mul_zero,
      zero_mul, le_refl]
  let s : ℝ := ‖x - y‖
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  -- Both comparison balls stay inside the box enlarged by two.
  have hbox (z : Point d) (hz : z ∈ box d R) :
      ball z (2 * s) ⊆ box d (R + 2) := by
    intro v hv
    have hvnorm : ‖v - z‖ < 2 * s := by simpa only [mem_ball, dist_eq_norm] using hv
    have hb (i : Fin d) : |v i - z i| ≤ 2 := by
      have ht := (norm_le_pi_norm (v - z) i).trans hvnorm.le
      change |v i - z i| ≤ 2 * s at ht
      exact ht.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hxy (by norm_num : (0 : ℝ) ≤ 2))
    constructor <;> intro i
    · have ht := (abs_le.mp (hb i)).1
      have hz' := hz.1 i
      change -(R + 2) ≤ v i
      linarith only [ht, hz']
    · have ht := (abs_le.mp (hb i)).2
      have hz' := hz.2 i
      change v i ≤ R + 2
      linarith only [ht, hz']
  have hxball : ball x s ⊆ box d (R + 2) :=
    (ball_subset_ball (by linarith only [hs] : s ≤ 2 * s)).trans (hbox x hx)
  have hyball := hbox y hy
  let S : Set (Point d) := (n : ℝ) • box d (R + 2)
  have hc : Continuous (fun v : Point d => (n : ℝ) • v) :=
    (continuous_id : Continuous (fun v : Point d => v)).const_smul (n : ℝ)
  have hS : IsCompact S := hcompact.image hc
  have hxS : ball ((n : ℝ) • x) ((n : ℝ) * s) ⊆ S := by
    simpa only [_root_.smul_ball hn.ne', Real.norm_eq_abs, abs_of_pos hn] using
      (Set.smul_set_mono hxball : (n : ℝ) • ball x s ⊆ S)
  have hyS : ball ((n : ℝ) • y) (2 * ((n : ℝ) * s)) ⊆ S := by
    rw [show 2 * ((n : ℝ) * s) = |(n : ℝ)| * (2 * s) by rw [abs_of_pos hn]; ring,
      ← Real.norm_eq_abs, ← _root_.smul_ball hn.ne']
    exact Set.smul_set_mono hyball
  have hdist : ‖(n : ℝ) • x - (n : ℝ) • y‖ ≤ (n : ℝ) * s := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hn]
  have hbound := hmod g S hS ((n : ℝ) • x) ((n : ℝ) • y)
    ((n : ℝ) * s) (mul_pos hn hs) hdist hxS hyS
  -- Haar change of variables supplies exactly the power n^d in the energy.
  have hdim : Module.finrank ℝ (Point d) = d := by simp [Point]
  have henergy : (∫ z in S, ‖gradient g z‖ ^ q) =
      (n : ℝ) ^ d * (∫ v in box d (R + 2), ‖gradient g ((n : ℝ) • v)‖ ^ q) := by
    have ht := Measure.setIntegral_comp_smul_of_pos volume
      (fun z : Point d => ‖gradient g z‖ ^ q) (box d (R + 2)) hn
    rw [hdim, smul_eq_mul] at ht
    rw [ht, ← mul_assoc, mul_inv_cancel₀ (pow_pos hn d).ne', one_mul]
  let E : ℝ := ∫ v in box d (R + 2), ‖gradient g ((n : ℝ) • v)‖ ^ q
  have hE : 0 ≤ E := integral_nonneg fun v => Real.rpow_nonneg (norm_nonneg _) _
  let a : ℝ := 1 - (d : ℝ) / q
  have hnscale : (n : ℝ) ^ a * ((n : ℝ) ^ d) ^ (1 / q) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    rw [show a + (d : ℝ) * (1 / q) = 1 by dsimp [a]; ring, Real.rpow_one]
  have hscale : (K * ((n : ℝ) * s) ^ a * ((n : ℝ) ^ d * E) ^ (1 / q)) / n =
      K * s ^ a * E ^ (1 / q) := by
    rw [Real.mul_rpow hn.le hs.le, Real.mul_rpow (pow_nonneg hn.le d) hE]
    calc
      _ = ((n : ℝ) ^ a * ((n : ℝ) ^ d) ^ (1 / q)) / n *
          (K * s ^ a * E ^ (1 / q)) := by ring
      _ = _ := by rw [hnscale, div_self hn.ne', one_mul]
  -- The factor n from oscillation cancels the radius and energy scale factors.
  rw [henergy] at hbound
  calc
    |scaledInterpolation g n x - scaledInterpolation g n y| =
        |multilinearInterpolation g ((n : ℝ) • x) - multilinearInterpolation g ((n : ℝ) • y)| / n := by
      rw [scaledInterpolation, scaledInterpolation, ← sub_div, abs_div, abs_of_pos hn]
    _ ≤ (K * ((n : ℝ) * s) ^ a * ((n : ℝ) ^ d * E) ^ (1 / q)) / n :=
      div_le_div_of_nonneg_right hbound.2 hn.le
    _ = _ := hscale

end ErgodicTheory.Shape
