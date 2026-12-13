module

public import KPZHorizon.Zhang.BurkeCorner

@[expose] public section

/-!
# Zhang's one-level Burke providers

The sign and terminal providers are exported by BurkeAux. The compact
diagonal limit follows Z `lem:covariance-kernel-limit`, including ZH-E8.
The free-energy and corner identities await mollified integration by parts.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- A shifted conditional tail reduces the mixed half-sign integral to the
complementary tail mass. The two tail replicas cancel by exchange symmetry;
Z, `eq:mixed-sign-identification`. -/
theorem mixed_half_sign_of_tail_switch (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (d : ℝ)
    (hpos : ∀ᵐ t ∂ν, 0 < t)
    (hswitch : μ.restrict (Ioi d) = μ (Ioi d) • ν.map (fun t => t + d)) :
    Integrable (fun z : ℝ × ℝ => (1 / 2 : ℝ) * SignType.sign (d + z.1 - z.2))
      (ν.prod μ) ∧
    (∫ z : ℝ × ℝ, (1 / 2 : ℝ) * SignType.sign (d + z.1 - z.2) ∂ν.prod μ) =
      (1 - (μ (Ioi d)).toReal) / 2 := by
  have hint (κ : Measure ℝ) [IsFiniteMeasure κ] (a : ℝ) :
      Integrable (fun t => (1 / 2 : ℝ) * SignType.sign (a - t)) κ :=
    (integrable_const (1 / 2 : ℝ)).mono'
      (measurable_half_sign.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using abs_half_sign_le (a - t))
  have hi : Integrable (fun z : ℝ × ℝ => (1 / 2 : ℝ) * SignType.sign (d + z.1 - z.2))
      (ν.prod μ) := (integrable_const (1 / 2 : ℝ)).mono'
    (measurable_half_sign.comp ((measurable_const.add measurable_fst).sub measurable_snd)).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using abs_half_sign_le _)
  have hid : Integrable (fun z : ℝ × ℝ => (1 / 2 : ℝ) * SignType.sign (z.1 - z.2))
      (ν.prod ν) := (integrable_const (1 / 2 : ℝ)).mono'
    (measurable_half_sign.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using abs_half_sign_le _)
  have hodd : Function.Odd (fun t : ℝ => (1 / 2 : ℝ) * SignType.sign t) := by
    intro t
    change (1 / 2 : ℝ) * SignType.sign (-t) = -((1 / 2 : ℝ) * SignType.sign t)
    rw [Left.sign_neg, SignType.coe_neg]
    ring
  have hcomp : (μ.restrict (Ioi d)ᶜ).real univ = 1 - (μ (Ioi d)).toReal := by
    rw [measureReal_restrict_apply_univ, probReal_compl_eq_one_sub measurableSet_Ioi]
    rfl
  -- Split the second replica at the switching height before integrating the first.
  have he : ∀ᵐ η ∂ν, (∫ γ, (1 / 2 : ℝ) * SignType.sign (d + η - γ) ∂μ) =
      (μ (Ioi d)).toReal * (∫ ρ, (1 / 2 : ℝ) * SignType.sign (η - ρ) ∂ν) +
        (1 - (μ (Ioi d)).toReal) / 2 := by
    filter_upwards [hpos] with η hη
    have htail : (∫ γ in Ioi d, (1 / 2 : ℝ) * SignType.sign (d + η - γ) ∂μ) =
        (μ (Ioi d)).toReal * (∫ ρ, (1 / 2 : ℝ) * SignType.sign (η - ρ) ∂ν) := by
      rw [hswitch, integral_smul_measure]
      change (μ (Ioi d)).toReal •
        (∫ γ, (1 / 2 : ℝ) * SignType.sign (d + η - γ)
          ∂ν.map (MeasurableEquiv.addRight d)) = _
      rw [integral_map_equiv]
      simp only [MeasurableEquiv.coe_addRight, smul_eq_mul]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun ρ => by
        change (1 / 2 : ℝ) * SignType.sign (d + η - (ρ + d)) = _
        rw [show d + η - (ρ + d) = η - ρ by ring]
    have hrest : (∫ γ in (Ioi d)ᶜ, (1 / 2 : ℝ) * SignType.sign (d + η - γ) ∂μ) =
        (1 - (μ (Ioi d)).toReal) / 2 := by
      have heq : (fun γ => (1 / 2 : ℝ) * SignType.sign (d + η - γ)) =ᵐ[μ.restrict (Ioi d)ᶜ]
          fun _ => (1 / 2 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi.compl] with γ hγ
        have hle : γ ≤ d := le_of_not_gt hγ
        have hp : 0 < d + η - γ := by linarith only [hη, hle]
        simp only [sign_pos hp, SignType.coe_one, mul_one]
      rw [integral_congr_ae heq, integral_const, hcomp, smul_eq_mul]
      ring
    rw [← integral_add_compl measurableSet_Ioi (hint μ (d + η)), htail, hrest]
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, integral_congr_ae he,
    integral_add (hid.integral_prod_left.const_mul _) (integrable_const _),
    integral_const_mul, ← integral_prod _ hid,
    (integral_odd_replica_difference ν _ hodd hid).2, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, mul_zero, zero_add]

/-- For a lower start strictly left of the marked start, the level-zero
sign pairing is exactly the terminal entrance probability;
Z, `eq:same-level-sign-identification`. -/
theorem same_level_sign_pairing_left {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (x y : ℝ) (hxy : x < y) :
    ∃ hpair : Integrable (pairingIntegrand (fun u => (1 / 2 : ℝ) * SignType.sign u) 0 x y)
      (replicaMeasure M 0 0 x y),
    pairingKernel M 0 0 x y ⟨fun u => (1 / 2 : ℝ) * SignType.sign u, hpair⟩ =
      terminalProbability M 0 x := by
  have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have hν : IsProbabilityMeasure (Q M 0 y 0) :=
    (truncatedQ_probability_provider M 0 y 0 fullCutoff (zeroTilt β)).2
  have hatom : NullSingletonClass (Q M 0 x 0) := (endpoint_atomless_provider M 0 x).2
  have hpos : ∀ᵐ η ∂Q M 0 y 0, 0 < η := by
    have h := (endpoint_atomless_provider M 0 y).1
    change ∀ᵐ η ∂Q M 0 y 0, η ∈ Ioi (0 : ℝ)
    apply (ae_mem_iff_measure_eq (μ := Q M 0 y 0) (s := Ioi (0 : ℝ))
      measurableSet_Ioi.nullMeasurableSet).2
    simpa only [measure_univ] using h
  have hs := one_jump_switch_provider M x y hxy
  have hp : ENNReal.ofReal (entranceProbability M 0 x y 1) = (Q M 0 x 0) (Ioi (y - x)) := by
    change ENNReal.ofReal (((Q M 0 x 0) (Ioi (y - x))).toReal) = _
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hp, show (fun η : ℝ => η + y - x) = (fun η => η + (y - x)) by funext η; ring] at hs
  obtain ⟨hA, hAval⟩ := mixed_half_sign_of_tail_switch (Q M 0 x 0) (Q M 0 y 0) (y - x) hpos hs
  have hB : Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign (y - x - γ)) (Q M 0 x 0) :=
    (integrable_const (1 / 2 : ℝ)).mono'
      (measurable_half_sign.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using abs_half_sign_le _)
  obtain ⟨hC, hCval⟩ := integral_half_sign_add (Q M 0 x 0) x
  have hBval : (∫ γ, (1 / 2 : ℝ) * SignType.sign (y - x - γ) ∂Q M 0 x 0) =
      1 / 2 - ((Q M 0 x 0) (Ioi (y - x))).toReal := by
    have he (γ : ℝ) : (1 / 2 : ℝ) * SignType.sign (y - x - γ) =
        -((1 / 2 : ℝ) * SignType.sign (-(y - x) + γ)) := by
      rw [show y - x - γ = -(-(y - x) + γ) by ring, Left.sign_neg, SignType.coe_neg]
      ring
    simp_rw [he]
    rw [integral_neg, (integral_half_sign_add (Q M 0 x 0) (-(y - x))).2, neg_neg]
    ring
  have hpair : Integrable (pairingIntegrand (fun u => (1 / 2 : ℝ) * SignType.sign u) 0 x y)
      (replicaMeasure M 0 0 x y) := by
    unfold replicaMeasure
    exact integrable_pairingIntegrand _ measurable_half_sign (1 / 2) abs_half_sign_le _ 0 x y
  have he : ∀ᵐ η ∂Q M 0 y 0, (∫ γ, pairingIntegrand
      (fun u => (1 / 2 : ℝ) * SignType.sign u) 0 x y (η, γ) ∂Q M 0 x 0) =
      2 * (∫ γ, (1 / 2 : ℝ) * SignType.sign (y - x + η - γ) ∂Q M 0 x 0) -
        (∫ γ, (1 / 2 : ℝ) * SignType.sign (y - x - γ) ∂Q M 0 x 0) +
          ∫ γ, (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0 := by
    filter_upwards [hpos] with η hη
    have hint : Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign (y - x + η - γ)) (Q M 0 x 0) :=
      (integrable_const (1 / 2 : ℝ)).mono'
        (measurable_half_sign.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using abs_half_sign_le _)
    have hsub : Integrable (fun γ => 2 * ((1 / 2 : ℝ) * SignType.sign (y - x + η - γ)) -
        (1 / 2 : ℝ) * SignType.sign (y - x - γ)) (Q M 0 x 0) := (hint.const_mul 2).sub hB
    calc
      _ = ∫ γ, (2 * ((1 / 2 : ℝ) * SignType.sign (y - x + η - γ)) -
          (1 / 2 : ℝ) * SignType.sign (y - x - γ)) +
          (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0 := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro γ
        change pairingIntegrand _ 0 x y (η, γ) = _
        simp only [pairingIntegrand, fourPoint, ↓reduceIte]
        rw [show y + η - x - γ = y - x + η - γ by ring,
          show y + η - x = y - x + η by ring,
          sign_pos (add_pos (sub_pos.mpr hxy) hη), sign_pos (sub_pos.mpr hxy), SignType.coe_one]
        ring
      _ = _ := by rw [integral_add hsub hC, integral_sub (hint.const_mul 2) hB, integral_const_mul]
  refine ⟨hpair, ?_⟩
  change (∫ z, pairingIntegrand (fun u => (1 / 2 : ℝ) * SignType.sign u) 0 x y z
    ∂(Q M 0 y 0).prod (Q M 0 x 0)) = _
  rw [integral_prod _ hpair, integral_congr_ae he]
  have hi : Integrable (fun η => 2 * (∫ γ, (1 / 2 : ℝ) * SignType.sign (y - x + η - γ) ∂Q M 0 x 0) -
      (∫ γ, (1 / 2 : ℝ) * SignType.sign (y - x - γ) ∂Q M 0 x 0)) (Q M 0 y 0) :=
    (hA.integral_prod_left.const_mul 2).sub (integrable_const _)
  rw [integral_add hi (integrable_const _),
    integral_sub (hA.integral_prod_left.const_mul 2) (integrable_const _),
    integral_const_mul, ← integral_prod _ hA, hAval, integral_const, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hBval, hCval]
  change 2 * ((1 - ((Q M 0 x 0) (Ioi (y - x))).toReal) / 2) -
    (1 / 2 - ((Q M 0 x 0) (Ioi (y - x))).toReal) +
    (terminalProbability M 0 x - 1 / 2) = terminalProbability M 0 x
  ring

/-- The off-diagonal level-zero sign kernel is identified by the one-jump
switch and replica exchange; Z, `eq:same-level-sign-identification`. -/
theorem same_level_sign_pairing {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (x y : ℝ) (hxy : x ≠ y) :
    ∃ hpair : Integrable (pairingIntegrand (fun u => (1 / 2 : ℝ) * SignType.sign u) 0 x y)
      (replicaMeasure M 0 0 x y),
    pairingKernel M 0 0 x y ⟨fun u => (1 / 2 : ℝ) * SignType.sign u, hpair⟩ =
      limitKernel M 0 x y := by
  have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have hν : IsProbabilityMeasure (Q M 0 y 0) :=
    (truncatedQ_probability_provider M 0 y 0 fullCutoff (zeroTilt β)).2
  rcases lt_or_gt_of_ne hxy with hleft | hright
  · obtain ⟨hi, he⟩ := same_level_sign_pairing_left M x y hleft
    refine ⟨hi, he.trans ?_⟩
    simp only [limitKernel, entranceProbability, ↓reduceIte,
      show ¬y - x < 0 by linarith only [hleft], Set.ofPred_false,
      measure_empty, ENNReal.toReal_zero, sub_zero,
      hxy.symm, false_and]
  · have hpair : Integrable (pairingIntegrand (fun u => (1 / 2 : ℝ) * SignType.sign u) 0 x y)
        (replicaMeasure M 0 0 x y) := by
      unfold replicaMeasure
      exact integrable_pairingIntegrand _ measurable_half_sign (1 / 2) abs_half_sign_le _ 0 x y
    obtain ⟨hyx, heyx⟩ := same_level_sign_pairing_left M y x hright
    have ho : Function.Odd (fun u : ℝ => (1 / 2 : ℝ) * SignType.sign u) := by
      intro u
      change (1 / 2 : ℝ) * SignType.sign (-u) = -((1 / 2 : ℝ) * SignType.sign u)
      rw [Left.sign_neg, SignType.coe_neg]
      ring
    obtain ⟨_, _, hs⟩ := pairing_zero_swap M 0 x y _ measurable_half_sign ho (1 / 2)
      abs_half_sign_le hpair hyx
    have hatomx : NullSingletonClass (Q M 0 x 0) := (endpoint_atomless_provider M 0 x).2
    have hatomy : NullSingletonClass (Q M 0 y 0) := (endpoint_atomless_provider M 0 y).2
    rw [heyx, (integral_half_sign_add (Q M 0 x 0) x).2,
      (integral_half_sign_add (Q M 0 y 0) y).2] at hs
    have hvalue : pairingKernel M 0 0 x y ⟨fun u => (1 / 2 : ℝ) * SignType.sign u, hpair⟩ =
        terminalProbability M 0 x - 1 := by
      change _ + terminalProbability M 0 y =
        (terminalProbability M 0 x - 1 / 2) + (terminalProbability M 0 y - 1 / 2) at hs
      linarith only [hs]
    refine ⟨hpair, hvalue.trans ?_⟩
    simp only [limitKernel, entranceProbability, ↓reduceIte,
      show y - x < 0 by linarith only [hright], Set.ofPred_true,
      measure_univ, ENNReal.toReal_one,
      hxy.symm, false_and, sub_zero]

/-- The level-zero diagonal converges almost surely uniformly on every
compact; Z, `eq:diagonal-kernel-limit`. -/
theorem diagonal_zero_limit_ae {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (J : Set ℝ) (hJ : IsCompact J) :
    ∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal => compactError J
      (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ 0 x x
        ⟨psi φ ε, pairing_integrable M ε x x 0⟩)
      (fun x => limitKernel M 0 x x)) mollificationLimit (𝓝 0) := by
  filter_upwards [shifted_primitive_uniform P hB hind] with M hM
  apply compactError_tendsto_zero_of_uniform
  intro η hη
  filter_upwards [hM J hJ η hη] with ε hε
  intro he x hx
  have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have hatom : NullSingletonClass (Q M 0 x 0) := (endpoint_atomless_provider M 0 x).2
  have hl : limitKernel M 0 x x =
      ∫ γ, (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0 := by
    rw [(integral_half_sign_add (Q M 0 x 0) x).2]
    simp only [limitKernel, terminalProbability, entranceProbability, sub_self,
      ↓reduceIte, lt_self_iff_false, Set.ofPred_false, measure_empty,
      ENNReal.toReal_zero, sub_zero, and_self]
    rfl
  rw [(diagonal_zero_pairing_eq M ⟨ε, he⟩ x _).2, hl]
  exact (hε he x x hx).2.2

/-- At terminal level the primitive estimate is uniform even when the
terminal spatial mark varies with the lower start; Z, `eq:off-diagonal-kernel-limit`
and `eq:diagonal-kernel-limit`, corrected by ZH-E8. -/
theorem terminal_kernel_limit_ae {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (y : ℝ → ℝ) (J : Set ℝ) (hJ : IsCompact J) :
    ∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal => compactError J
      (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ 1 x (y x)
        ⟨psi φ ε, pairing_integrable M ε x (y x) 1⟩)
      (fun x => limitKernel M 1 x (y x))) mollificationLimit (𝓝 0) := by
  filter_upwards [shifted_primitive_uniform P hB hind] with M hM
  apply compactError_tendsto_zero_of_uniform
  intro η hη
  filter_upwards [hM J hJ (η / 2) (half_pos hη)] with ε hε
  intro he x hx
  rw [(terminal_pairing_difference M ⟨ε, he⟩ x (y x) _).2.2,
    (terminal_limit_eq_sign M x (y x)).2.2]
  let A := ∫ γ, psi φ ⟨ε, he⟩ (x + γ) ∂Q M ⟨ε, he.le⟩ x 0
  let B := ∫ γ, psi φ ⟨ε, he⟩ (x - y x + γ) ∂Q M ⟨ε, he.le⟩ x 0
  let C := ∫ γ, (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0
  let D := ∫ γ, (1 / 2 : ℝ) * SignType.sign (x - y x + γ) ∂Q M 0 x 0
  change |(A - B) - (C - D)| < η
  have hA : |A - C| < η / 2 := (hε he x x hx).2.2
  have hB : |B - D| < η / 2 := (hε he x (x - y x) hx).2.2
  calc
    _ = |(A - C) - (B - D)| := by congr 1; ring
    _ ≤ |A - C| + |B - D| := abs_sub _ _
    _ < η / 2 + η / 2 := add_lt_add hA hB
    _ = η := by ring

/-- The terminal diagonal converges to the full entrance weight, uniformly
on a compact on one event; Z, `eq:diagonal-kernel-limit`, corrected by ZH-E8. -/
theorem diagonal_terminal_limit_ae {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (J : Set ℝ) (hJ : IsCompact J) :
    ∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal => compactError J
      (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ 1 x x
        ⟨psi φ ε, pairing_integrable M ε x x 1⟩)
      (fun x => limitKernel M 1 x x)) mollificationLimit (𝓝 0) := by
  exact terminal_kernel_limit_ae P hB hind id J hJ

/-- The same-level off-diagonal error tends to zero uniformly on the compact.
The mixed replica term uses one uniform primitive estimate and one change of
law; Z, eq:sign-kernel-convergence and eq:off-diagonal-kernel-limit. -/
theorem same_level_kernel_limit_ae {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (y : ℝ) (I : Set ℝ) (hI : IsCompact I) (hIy : y ∉ I) :
    ∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal => compactError I
      (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ 0 x y
        ⟨psi φ ε, pairing_integrable M ε x y 0⟩)
      (fun x => limitKernel M 0 x y)) mollificationLimit (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hI.isClosed.isOpen_compl.mem_nhds hIy)
  have hgap (x : ℝ) (hx : x ∈ I) : r ≤ |y - x| := by
    by_contra! h
    apply hball (show x ∈ Metric.ball y r by simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using h) hx
  filter_upwards [shifted_primitive_uniform P hB hind,
    endpoint_tv_converges_provider P hB hind] with M hshift hTV
  apply compactError_tendsto_zero_of_uniform
  intro η hη
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < r / (2 * φ.radius) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hr (mul_pos (by norm_num) φ.radius_pos)))
  filter_upwards [hshift (insert y I) (hI.insert y) (η / 12) (by positivity),
    (hTV 0 {y} (isCompact_singleton)).2 (η / 2) (half_pos hη), hsmall] with ε hs ht heps
  intro he x hx
  have hμ₀ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have hμ₁ : IsProbabilityMeasure (Q M ⟨ε, he.le⟩ x 0) :=
    (truncatedQ_probability_provider M _ x 0 fullCutoff (zeroTilt β)).2
  have hν₀ : IsProbabilityMeasure (Q M 0 y 0) :=
    (truncatedQ_probability_provider M 0 y 0 fullCutoff (zeroTilt β)).2
  have hν₁ : IsProbabilityMeasure (Q M ⟨ε, he.le⟩ y 0) :=
    (truncatedQ_probability_provider M _ y 0 fullCutoff (zeroTilt β)).2
  let σ : ℝ → ℝ := fun u => (1 / 2 : ℝ) * SignType.sign u
  have hσm : Measurable σ := measurable_half_sign
  have hσb (u : ℝ) : |σ u| ≤ 1 / 2 := abs_half_sign_le u
  have hψm : Measurable (psi φ ⟨ε, he⟩) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact (φ.covariancePrimitive_properties_provider ⟨ε, he⟩).2.1.continuous.measurable
  have hψb := (psi_properties_provider φ ⟨ε, he⟩).2.2.2.2.2.1
  have hψo := (psi_properties_provider φ ⟨ε, he⟩).2.2.2.2.1
  have hσo : Function.Odd σ := by
    intro u
    change (1 / 2 : ℝ) * SignType.sign (-u) = -((1 / 2 : ℝ) * SignType.sign u)
    rw [Left.sign_neg, SignType.coe_neg]; ring
  -- Uniformity in the shift controls the inner integral for every first replica.
  let A : ℝ × ℝ → ℝ := fun z => psi φ ⟨ε, he⟩ (y + z.1 - x - z.2)
  let a : ℝ × ℝ → ℝ := fun z => σ (y + z.1 - x - z.2)
  have hAm : Measurable A := hψm.comp (((measurable_const.add measurable_fst).sub_const x).sub measurable_snd)
  have ham : Measurable a := hσm.comp (((measurable_const.add measurable_fst).sub_const x).sub measurable_snd)
  have hA := integrable_bounded_test ((Q M ⟨ε, he.le⟩ y 0).prod (Q M ⟨ε, he.le⟩ x 0)) A hAm (1 / 2) (fun z => hψb _)
  have ha := integrable_bounded_test ((Q M 0 y 0).prod (Q M 0 x 0)) a ham (1 / 2) (fun z => hσb _)
  have ha₁ := integrable_bounded_test ((Q M ⟨ε, he.le⟩ y 0).prod (Q M 0 x 0)) a ham (1 / 2) (fun z => hσb _)
  have hinner (z : ℝ) : Integrable (fun t => A (z, t)) (Q M ⟨ε, he.le⟩ x 0) ∧
      Integrable (fun t => a (z, t)) (Q M 0 x 0) ∧
      |(∫ t, A (z, t) ∂Q M ⟨ε, he.le⟩ x 0) - ∫ t, a (z, t) ∂Q M 0 x 0| ≤ η / 12 := by
    refine ⟨integrable_bounded_test _ _ (hAm.comp (measurable_const.prodMk measurable_id)) _ (fun t => hψb _),
      integrable_bounded_test _ _ (ham.comp (measurable_const.prodMk measurable_id)) _ (fun t => hσb _), ?_⟩
    have h := (hs he x (x - y - z) (mem_insert_of_mem _ hx)).2.2.le
    have heψ (t : ℝ) : A (z, t) = -psi φ ⟨ε, he⟩ (x - y - z + t) := by
      dsimp [A]; rw [show y + z - x - t = -(x - y - z + t) by ring, hψo]
    have heσ (t : ℝ) : a (z, t) = -σ (x - y - z + t) := by
      dsimp [a]; rw [show y + z - x - t = -(x - y - z + t) by ring, hσo]
    simp_rw [heψ, heσ, integral_neg]
    simpa only [neg_sub_neg, abs_sub_comm] using h
  have hg : Measurable (fun z => ∫ t, a (z, t) ∂Q M 0 x 0) :=
    ham.stronglyMeasurable.integral_prod_right'.measurable
  have hgb (z : ℝ) : |∫ t, a (z, t) ∂Q M 0 x 0| ≤ 1 / 2 := by
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := Q M 0 x 0) (f := fun t => a (z, t))
        (C := 1 / 2) (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hσb _)
  obtain ⟨_, _, htv, houter⟩ := Q_integral_tv_bound M ⟨ε, he.le⟩ y 0 _ hg (1 / 2) hgb
  have hcross := two_replica_integral_error (Q M 0 y 0) (Q M ⟨ε, he.le⟩ y 0)
    (Q M 0 x 0) (Q M ⟨ε, he.le⟩ x 0) A a hA ha ha₁ _ _ hinner houter
  -- Expand the rectangular increment into the five guarded scalar integrals.
  have hBψ := integrable_bounded_test (Q M ⟨ε, he.le⟩ x 0) (fun t => psi φ ⟨ε, he⟩ (y - x - t))
    (hψm.comp (measurable_const.sub measurable_id)) _ (fun t => hψb _)
  have hBσ := integrable_bounded_test (Q M 0 x 0) (fun t => σ (y - x - t))
    (hσm.comp (measurable_const.sub measurable_id)) _ (fun t => hσb _)
  have hCψ := integrable_bounded_test (Q M ⟨ε, he.le⟩ y 0) (fun t => psi φ ⟨ε, he⟩ (y + t - x))
    (hψm.comp ((measurable_const.add measurable_id).sub_const x)) _ (fun t => hψb _)
  have hCσ := integrable_bounded_test (Q M 0 y 0) (fun t => σ (y + t - x))
    (hσm.comp ((measurable_const.add measurable_id).sub_const x)) _ (fun t => hσb _)
  have hEψ := (hs he x x (mem_insert_of_mem _ hx)).1
  have hEσ := (hs he x x (mem_insert_of_mem _ hx)).2.1
  obtain ⟨_, hexp⟩ := integral_pairing_zero (Q M ⟨ε, he.le⟩ x 0) (Q M ⟨ε, he.le⟩ y 0)
    _ x y hA hBψ hCψ hEψ
  obtain ⟨_, hlim⟩ := integral_pairing_zero (Q M 0 x 0) (Q M 0 y 0) σ x y ha hBσ hCσ hEσ
  obtain ⟨hp, hpval⟩ := same_level_sign_pairing M x y (by intro h; exact hIy (h ▸ hx))
  have hBerr : |(∫ t, psi φ ⟨ε, he⟩ (y - x - t) ∂Q M ⟨ε, he.le⟩ x 0) -
      ∫ t, σ (y - x - t) ∂Q M 0 x 0| ≤ η / 12 := by
    have heψ (t : ℝ) : psi φ ⟨ε, he⟩ (y - x - t) = -psi φ ⟨ε, he⟩ (x - y + t) := by
      rw [show y - x - t = -(x - y + t) by ring, hψo]
    have heσ (t : ℝ) : σ (y - x - t) = -σ (x - y + t) := by
      rw [show y - x - t = -(x - y + t) by ring, hσo]
    simp_rw [heψ, heσ, integral_neg]
    simpa only [neg_sub_neg, abs_sub_comm] using (hs he x (x - y) (mem_insert_of_mem _ hx)).2.2.le
  have hCerr : |(∫ t, psi φ ⟨ε, he⟩ (y + t - x) ∂Q M ⟨ε, he.le⟩ y 0) -
      ∫ t, σ (y + t - x) ∂Q M 0 y 0| ≤ η / 12 := by
    simpa only [show ∀ t : ℝ, y + t - x = y - x + t by intro t; ring] using
      (hs he y (y - x) (mem_insert _ _)).2.2.le
  have heq : psi φ ⟨ε, he⟩ (y - x) = σ (y - x) := by
    apply (psi_properties_provider φ ⟨ε, he⟩).2.2.2.2.2.2.2
    exact (show 2 * φ.radius * ε < r by
      have h := (lt_div_iff₀ (mul_pos (by norm_num) φ.radius_pos)).mp heps
      simpa only [mul_comm] using h).trans_le (hgap x hx)
  change |(∫ z, pairingIntegrand (psi φ ⟨ε, he⟩) 0 x y z
    ∂(Q M ⟨ε, he.le⟩ y 0).prod (Q M ⟨ε, he.le⟩ x 0)) - limitKernel M 0 x y| < η
  rw [← hpval, hexp]
  change |_ - ∫ z, pairingIntegrand σ 0 x y z ∂(Q M 0 y 0).prod (Q M 0 x 0)| < η
  rw [hlim]
  have hd : |psi φ ⟨ε, he⟩ (y - x) - σ (y - x)| ≤ 0 := by rw [heq, sub_self, abs_zero]
  have herr := pairing_expansion_error _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcross hBerr hCerr hd
    (hs he x x (mem_insert_of_mem _ hx)).2.2.le
  apply herr.trans_lt
  have ht' := ht he y (mem_singleton y)
  linarith only [ht', hη]


-- ERRATUM ZH-E8: The terminal endpoint contributes the full weight.
/-- Diagonal pairing limit with the half-weight only at level zero;
Z, `eq:diagonal-kernel-limit`. -/
theorem covariance_kernel_limit_diagonal_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (k : Fin 2) (J : Set ℝ) (hJ : IsCompact J) :
    ∃ hpair : ∀ (M : Model β φ.toFun) (ε : PositiveReal) (x : ℝ),
      Integrable (pairingIntegrand (psi φ ε) k x x)
        (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x x),
      (∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal => compactError J
        (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
          ⟨psi φ ε, hpair M ε x⟩) (fun x => limitKernel M k x x))
        mollificationLimit (𝓝 0)) ∧
      ∀ p : ℝ, 1 ≤ p →
        (∀ ε : PositiveReal, AEMeasurable (fun M => compactError J
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
            ⟨psi φ ε, hpair M ε x⟩) (fun x => limitKernel M k x x)) P ∧
          (∫⁻ M, (compactError J
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
            ⟨psi φ ε, hpair M ε x⟩) (fun x => limitKernel M k x x)) ^ p ∂P) < ∞) ∧
        Tendsto (fun ε : PositiveReal => ∫⁻ M, (compactError J
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
            ⟨psi φ ε, hpair M ε x⟩) (fun x => limitKernel M k x x)) ^ p ∂P)
          mollificationLimit (𝓝 0) := by
  let hpair := fun (M : Model β φ.toFun) (ε : PositiveReal) (x : ℝ) =>
    pairing_integrable M ε x x k
  let e (ε : PositiveReal) (M : Model β φ.toFun) := compactError J
    (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x ⟨psi φ ε, hpair M ε x⟩)
    (fun x => limitKernel M k x x)
  -- Replica cancellation and the small-diagonal estimate give the pathwise limit.
  have hl : ∀ᵐ M ∂P, Tendsto (fun ε => e ε M) mollificationLimit (𝓝 0) := by
    by_cases hk : k = 0
    · subst k
      exact diagonal_zero_limit_ae P hB hind J hJ
    · have hk1 : k = 1 := by omega
      subst k
      exact diagonal_terminal_limit_ae P hB hind J hJ
  have hm (ε : PositiveReal) : AEMeasurable (e ε) P :=
    aemeasurable_diagonal_error P hB ε k J
  have hb (ε : PositiveReal) (M : Model β φ.toFun) : e ε M ≤ ENNReal.ofReal (9 / 2) :=
    diagonal_pairing_compactError_le M ε k J (hpair M ε)
  refine ⟨hpair, hl, fun p hp => ?_⟩
  -- One deterministic bound supplies every finite moment by dominated convergence.
  have : mollificationLimit.IsCountablyGenerated := by
    unfold mollificationLimit
    infer_instance
  obtain ⟨hi, ht⟩ := bounded_error_moments P mollificationLimit e (ENNReal.ofReal (9 / 2))
    ENNReal.ofReal_ne_top hm hb hl p (lt_of_lt_of_le zero_lt_one hp)
  exact ⟨fun ε => ⟨hm ε, (hi ε).2⟩, ht⟩

/-- Off-diagonal pairing limit, almost surely uniformly on a fixed compact and
in every finite `L^p` of that uniform error; Z, `eq:off-diagonal-kernel-limit`. -/
theorem covariance_kernel_limit_off_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (k : Fin 2) (y : ℝ) (I : Set ℝ)
    (hI : IsCompact I) (hIy : y ∉ I) :
    ∃ hpair : ∀ (M : Model β φ.toFun) (ε : PositiveReal) (x y : ℝ) (k : Fin 2),
      Integrable (pairingIntegrand (psi φ ε) k x y)
        (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y),
      (∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal => compactError I
        (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
          ⟨psi φ ε, hpair M ε x y k⟩) (fun x => limitKernel M k x y))
        mollificationLimit (𝓝 0)) ∧
      ∀ p : ℝ, 1 ≤ p →
        (∀ ε : PositiveReal, AEMeasurable (fun M => compactError I
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
            ⟨psi φ ε, hpair M ε x y k⟩) (fun x => limitKernel M k x y)) P ∧
          (∫⁻ M, (compactError I
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
            ⟨psi φ ε, hpair M ε x y k⟩) (fun x => limitKernel M k x y)) ^ p ∂P) < ∞) ∧
        Tendsto (fun ε : PositiveReal => ∫⁻ M, (compactError I
          (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
            ⟨psi φ ε, hpair M ε x y k⟩) (fun x => limitKernel M k x y)) ^ p ∂P)
          mollificationLimit (𝓝 0) := by
  let hpair := fun (M : Model β φ.toFun) (ε : PositiveReal) (x y : ℝ) (k : Fin 2) =>
    pairing_integrable M ε x y k
  let e (ε : PositiveReal) (M : Model β φ.toFun) := compactError I
    (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y ⟨psi φ ε, hpair M ε x y k⟩)
    (fun x => limitKernel M k x y)
  -- The replica switch identifies the level-zero limit; the terminal formula is one-replica.
  have hl : ∀ᵐ M ∂P, Tendsto (fun ε => e ε M) mollificationLimit (𝓝 0) := by
    by_cases hk : k = 0
    · subst k
      exact same_level_kernel_limit_ae P hB hind y I hI hIy
    · have hk1 : k = 1 := by omega
      subst k
      exact terminal_kernel_limit_ae P hB hind (fun _ => y) I hI
  have hm (ε : PositiveReal) : AEMeasurable (e ε) P :=
    aemeasurable_off_error P hB ε k y I hIy
  have hb (ε : PositiveReal) (M : Model β φ.toFun) : e ε M ≤ ENNReal.ofReal (9 / 2) :=
    pairing_compactError_le M ε k y I (fun x => hpair M ε x y k)
  refine ⟨hpair, hl, fun p hp => ?_⟩
  -- The uniform deterministic bound supplies all finite moments by dominated convergence.
  have : mollificationLimit.IsCountablyGenerated := by
    unfold mollificationLimit
    infer_instance
  obtain ⟨hi, ht⟩ := bounded_error_moments P mollificationLimit e (ENNReal.ofReal (9 / 2))
    ENNReal.ofReal_ne_top hm hb hl p (lt_of_lt_of_le zero_lt_one hp)
  exact ⟨fun ε => ⟨hm ε, (hi ε).2⟩, ht⟩

/-- Unmollified free energies inherit their finite moments by subtracting the
proved mollification error from one fixed mollified free energy;
Z, `thm:multilevel-identity`, R, `LPcvg_eps`. -/
theorem free_energy_zero_memLp {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (x : ℝ) (k : Fin 2) (p : ℝ) (hp : 1 ≤ p) :
    MemLp (fun M => F M 0 x k) (ENNReal.ofReal p) P := by
  let ε : PositiveReal := ⟨1 / 2, by norm_num⟩
  have hε := free_energy_memLp P hB ε x k p (lt_of_lt_of_le zero_lt_one hp)
  have hd := (free_energy_lp_converges_provider P hB hind x k p hp).1
    ⟨ε.val, ε.property.le⟩ (by norm_num [ε])
  have h := hε.sub hd
  exact h.ae_eq (Eventually.of_forall fun M => by
    change F M ⟨ε.val, ε.property.le⟩ x k -
      (F M ⟨ε.val, ε.property.le⟩ x k - F M 0 x k) = F M 0 x k
    exact sub_sub_cancel _ _)

/-- The unmollified expected product in the free-energy identity is
integrable at every point; Z, `thm:multilevel-identity`. -/
theorem integrable_free_energy_test_product {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (x : ℝ) :
    Integrable (fun M => test.val (freeEnergyVector M 0 y k) * F M 0 x 0) P := by
  have hX : MemLp (fun M => freeEnergyVector M 0 y k) 2 P :=
    MemLp.of_eval fun j => by
      change MemLp (fun M => F M 0 (y j) (k j)) 2 P
      simpa only [ENNReal.ofReal_ofNat] using
        free_energy_zero_memLp P hB hind (y j) (k j) 2 (by norm_num)
  have hT := bounded_gradient_test_memLp_two P _ hX test
  have hF : MemLp (fun M => F M 0 x 0) 2 P := by
    simpa only [ENNReal.ofReal_ofNat] using free_energy_zero_memLp P hB hind x 0 2 (by norm_num)
  exact hT.integrable_mul hF

/-- The common shift of all vertices has zero total derivative;
Z, `eq:total-derivative-zero`. -/
theorem vertex_total_derivative_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (v : Fin n → ℝ) (hf : DifferentiableAt ℝ f v)
    (hshift : ∀ t : ℝ, f (v + t • ∑ r : Fin n, Pi.single r (1 : ℝ)) = f v) :
    (∑ r, fderiv ℝ f v (Pi.single r 1)) = 0 :=
  vertex_shift_derivative f v Finset.univ hf (fun _ => f v) 0 (hasDerivAt_const 0 (f v)) hshift

/-- Adding and subtracting the mixed term controls the expected derivative
error; Z, `eq:uniform-derivative-limit`, `eq:multilevel-diagonal`. -/
theorem integral_pair_product_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f g F G : Ω → ℝ) (hf : Integrable f P) (hg : Integrable g P)
    (hF : Integrable F P) (hG : Integrable G P) (B C : ℝ)
    (hgb : ∀ᵐ ω ∂P, |g ω| ≤ B) (hFb : ∀ᵐ ω ∂P, |F ω| ≤ C) :
    Integrable (fun ω => F ω * f ω) P ∧ Integrable (fun ω => G ω * g ω) P ∧
    Integrable (fun ω => |f ω - g ω|) P ∧ Integrable (fun ω => |F ω - G ω|) P ∧
    |(∫ ω, F ω * f ω ∂P) - ∫ ω, G ω * g ω ∂P| ≤
      C * (∫ ω, |f ω - g ω| ∂P) + B * ∫ ω, |F ω - G ω| ∂P := by
  -- The first change holds the mollified kernel fixed.
  obtain ⟨hFf, _, hfg, he₁⟩ := integral_density_change_bound P f g F
    hf hg hF.aestronglyMeasurable C hFb
  -- The second change holds the limiting test derivative fixed.
  obtain ⟨_, hGg, hFG, he₂⟩ := integral_density_change_bound P F G g
    hF hG hg.aestronglyMeasurable B hgb
  have he₂' : |(∫ ω, F ω * g ω ∂P) - ∫ ω, G ω * g ω ∂P| ≤
      B * ∫ ω, |F ω - G ω| ∂P := by simpa only [mul_comm] using he₂
  refine ⟨hFf, ?_, hfg, hFG, ?_⟩
  · simpa only [mul_comm] using hGg
  · exact (abs_sub_le _ (∫ ω, F ω * g ω ∂P) _).trans (add_le_add he₁ he₂')

/-- The diagonal and white-noise contractions give the Gamma operator after
the first-jump identity; Z, `eq:global-Gamma-Stein`, `eq:corner-diagonal-identity`. -/
theorem corner_gamma_cancellation (β V H D N A R : ℝ) (hβ : β ≠ 0)
    (hd : D = -(β / 2) * V + (1 / 2) * H)
    (hn : N = -(β / 2) * V - (1 / 2) * H)
    (hs : D + N = A - R / β) :
    V + (β⁻¹ * A - R / β ^ 2) = 0 := by
  have h : -β * V = A - R / β := by linarith only [hd, hn, hs]
  field_simp [hβ] at h ⊢
  nlinarith only [h]

end KPZHorizon.Zhang
