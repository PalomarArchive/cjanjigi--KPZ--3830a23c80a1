module

public import KPZHorizon.Zhang.BurkeLimits
public import KPZHorizon.Zhang.ModelIBPRemoval
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Instances.Sign
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

@[expose] public section

/-!
# Measurability and expectation steps for Zhang's Burke argument

Countable dense evaluation of the compact uniform error, and the integrable
test factors consumed by Z `lem:covariance-kernel-limit` and
`thm:multilevel-identity`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- Continuous spatial sections reduce a compact supremum to countably many
evaluations on one full-measure event; Z, `lem:covariance-kernel-limit`. -/
theorem aemeasurable_compactError {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : Set ℝ) (f g : Ω → ℝ → ℝ)
    (hf : ∀ x, AEMeasurable (fun ω => f ω x) P)
    (hg : ∀ x, AEMeasurable (fun ω => g ω x) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (f ω) K ∧ ContinuousOn (g ω) K) :
    AEMeasurable (fun ω => compactError K (f ω) (g ω)) P := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense K
  have : Countable D := hD.to_subtype
  have hm : AEMeasurable
      (fun ω => ⨆ x : D, ENNReal.ofReal (|f ω x.val.val - g ω x.val.val|)) P :=
    AEMeasurable.iSup fun x =>
      (continuous_abs.measurable.comp_aemeasurable ((hf _).sub (hg _))).ennreal_ofReal
  apply hm.congr
  filter_upwards [hc] with ω hω
  have hcont : Continuous (fun x : K => ENNReal.ofReal (|f ω x.val - g ω x.val|)) :=
    ENNReal.continuous_ofReal.comp
      ((continuousOn_iff_continuous_domRestrict.mp hω.1).sub
        (continuousOn_iff_continuous_domRestrict.mp hω.2)).abs
  exact hd.ciSup hcont (OrderTop.bddAbove _)

/-- The endpoint density is jointly measurable in the model and jump;
Z, `eq:Q`. -/
theorem measurable_endpoint_density {β : PositiveReal} {φ : RealMollifier}
    (ε : ℝ≥0) (x : ℝ) (k : Fin 2) :
    Measurable (fun z : Model β φ.toFun × ℝ =>
      density z.1 ε x k fullCutoff (zeroTilt β) z.2) := by
  have hE (i : Fin 2) : Measurable (fun z : Model β φ.toFun × ℝ =>
      environment z.1 ε i (x + z.2)) :=
    (measurable_environment ε i).comp
      (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have h0 : Measurable (fun z : Model β φ.toFun × ℝ => environment z.1 ε 0 x) :=
    (measurable_environment ε 0).comp (measurable_fst.prodMk measurable_const)
  have hH : Measurable (fun z : Model β φ.toFun × ℝ =>
      hamiltonian (environment z.1 ε) x k z.2) := by
    unfold hamiltonian
    split
    · exact (hE 1).add ((hE 0).sub h0)
    · exact (hE 1).add measurable_const
  have hZ : Measurable (fun z : Model β φ.toFun × ℝ => Z z.1 ε x k) :=
    (measurable_Z ε k).comp (measurable_fst.prodMk measurable_const)
  have he (M : Model β φ.toFun) (t : ℝ) :
      density M ε x k fullCutoff (zeroTilt β) t =
        normalization β k * Real.exp (β.val * hamiltonian (environment M ε) x k t) /
          Z M ε x k := by
    simp only [density, PathLaws.StationaryOneLevel.weight, fullCutoff, zeroTilt,
      zero_mul, zero_add, ENNReal.ofReal_lt_top, ↓reduceIte, mul_one]
    rfl
  simp_rw [he]
  exact ((hH.const_mul β.val).exp.const_mul _).div hZ

/-- Bounded jointly measurable endpoint tests have measurable expectations;
Z, `eq:sign-kernel-convergence`. -/
theorem measurable_endpoint_integral {β : PositiveReal} {φ : RealMollifier}
    (ε : ℝ≥0) (x : ℝ) (k : Fin 2)
    (f : Model β φ.toFun × ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hb : ∀ M t, |f (M, t)| ≤ C) :
    (∀ M, Integrable (fun t => f (M, t)) (Q M ε x k)) ∧
      Measurable (fun M => ∫ t, f (M, t) ∂Q M ε x k) := by
  have hν : SFinite (reference β k) := reference_sfinite β k
  have hm := (hf.mul (measurable_endpoint_density ε x k)).stronglyMeasurable.integral_prod_right'
    (ν := reference β k)
  have he (M : Model β φ.toFun) := integral_Q_eq_density M ε x k (fun t => f (M, t))
    (hf.comp (measurable_const.prodMk measurable_id)) C (hb M)
  refine ⟨fun M => (he M).1, ?_⟩
  have heq : (fun M => ∫ t, f (M, t) ∂Q M ε x k) =
      fun M => ∫ t, f (M, t) * density M ε x k fullCutoff (zeroTilt β) t ∂reference β k :=
    funext fun M => (he M).2.2
  rw [heq]
  exact hm.measurable

/-- A bounded endpoint test with almost-everywhere continuous spatial
sections has a continuous quenched expectation on polynomial pinned inputs;
Z, `eq:spatial-TV-continuity`, `eq:sign-kernel-convergence`. -/
theorem continuous_endpoint_integral {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hzero : ∀ i, M.val.val i 0 = 0)
    (ε : ℝ≥0) (b : ℝ × ℝ → ℝ) (hb : Measurable b) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x t, |b (x, t)| ≤ C)
    (hcont : ∀ x, ∀ᵐ t ∂reference β 0, ContinuousAt (fun u => b (u, t)) x) :
    (∀ x, Integrable (fun t => b (x, t)) (Q M.val ε x 0)) ∧
      Continuous (fun x => ∫ t, b (x, t) ∂Q M.val ε x 0) := by
  have hU : Continuous (fun x => ∫ t, b (x, t) *
      Real.exp (β.val * hamiltonian (environment M.val ε) x 0 t) ∂reference β 0) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    obtain ⟨A, hA, hH⟩ := hamiltonian_bounded_scale_bound M
      (Icc (a - 1) (a + 1)) isCompact_Icc ε
    let g : ℝ → ℝ := fun t => C * Real.exp (β.val * A * (1 + |t| ^ (3 / 4 : ℝ)))
    have hg : Integrable g (reference β 0) :=
      (integrable_reference_exp_sublinear β _ (mul_nonneg β.property.le hA.le)).const_mul C
    apply continuousAt_of_dominated (bound := g)
    · apply Eventually.of_forall
      intro x
      exact ((hb.comp (measurable_const.prodMk measurable_id)).mul
        (Real.continuous_exp.comp ((continuous_hamiltonian_jump M.val ε x).const_mul _)).measurable).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : a - 1 < a) (by linarith : a < a + 1)] with x hx
      apply Eventually.of_forall
      intro t
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul (hbound x t) _ (Real.exp_nonneg _) hC
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (hH ε x t le_rfl ⟨hx.1.le, hx.2.le⟩)) β.property.le).trans_eq (by ring)
    · exact hg
    · filter_upwards [hcont a] with t ht
      have h0 := continuous_environment M.val ε 0
      have h1 := continuous_environment M.val ε 1
      have hh : Continuous (fun x => hamiltonian (environment M.val ε) x 0 t) := by
        change Continuous (fun x => environment M.val ε 1 (x + t) +
          (environment M.val ε 0 (x + t) - environment M.val ε 0 x))
        exact (h1.comp (continuous_id.add_const t)).add
          ((h0.comp (continuous_id.add_const t)).sub h0)
      exact ht.mul ((Real.continuous_exp.comp (hh.const_mul _)).continuousAt)
  have he (x : ℝ) := integral_Q_eq_density M.val ε x 0 (fun t => b (x, t))
    (hb.comp (measurable_const.prodMk measurable_id)) C (hbound x)
  refine ⟨fun x => (he x).1, ?_⟩
  have heq : (fun x => ∫ t, b (x, t) ∂Q M.val ε x 0) =
      fun x => (normalization β 0 / Z M.val ε x 0) * ∫ t, b (x, t) *
        Real.exp (β.val * hamiltonian (environment M.val ε) x 0 t) ∂reference β 0 := by
    funext x
    rw [(he x).2.2, ← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    have hd : density M.val ε x 0 fullCutoff (zeroTilt β) t =
        normalization β 0 * Real.exp (β.val * hamiltonian (environment M.val ε) x 0 t) /
          Z M.val ε x 0 := by
      simp only [density, PathLaws.StationaryOneLevel.weight, fullCutoff, zeroTilt,
        zero_mul, zero_add, ENNReal.ofReal_lt_top, ↓reduceIte, mul_one]
      rfl
    change b (x, t) * density M.val ε x 0 fullCutoff (zeroTilt β) t = _
    rw [hd]
    ring
  rw [heq]
  have hZ : Continuous (fun x => Z M.val ε x 0) :=
    (jointly_continuous_Z M hzero 0).comp (continuous_const.prodMk continuous_id)
  exact (continuous_const.div hZ (fun x =>
    (partition_pos_provider M.val ε x 0 fullCutoff (zeroTilt β)).2.ne')).mul hU

/-- The half-sign is continuous away from its single discontinuity;
Z, `eq:sign-kernel-convergence`. -/
theorem continuousAt_half_sign {a : ℝ} (ha : a ≠ 0) :
    ContinuousAt (fun u : ℝ => (1 / 2 : ℝ) * SignType.sign u) a := by
  have hc : Continuous (fun s : SignType => (s : ℝ)) := continuous_of_discreteTopology
  exact (hc.continuousAt.comp (continuousAt_sign_of_ne_zero ha)).const_mul _

/-- The two spatial sections in the diagonal compact error are continuous on
polynomial pinned models; Z, `eq:diagonal-kernel-limit`. -/
theorem continuous_diagonal_kernels {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hzero : ∀ i, M.val.val i 0 = 0)
    (ε : PositiveReal) (k : Fin 2) :
    Continuous (fun x => pairingKernel M.val ⟨ε.val, ε.property.le⟩ k x x
      ⟨psi φ ε, pairing_integrable M.val ε x x k⟩) ∧
      Continuous (fun x => limitKernel M.val k x x) := by
  have hp := psi_properties_provider φ ε
  have hc : Continuous (psi φ ε) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous
  have hA := (continuous_endpoint_integral M hzero ⟨ε.val, ε.property.le⟩
    (fun z => psi φ ε (z.1 + z.2)) (hc.measurable.comp (measurable_fst.add measurable_snd))
    (1 / 2) (by norm_num) (fun x t => hp.2.2.2.2.2.1 (x + t))
    (fun _ => Eventually.of_forall fun t =>
      (hc.comp (continuous_id.add_const t)).continuousAt)).2
  have hB := (continuous_endpoint_integral M hzero ⟨ε.val, ε.property.le⟩
    (fun z => psi φ ε z.2) (hc.measurable.comp measurable_snd)
    (1 / 2) (by norm_num) (fun _ t => hp.2.2.2.2.2.1 t)
    (fun _ => Eventually.of_forall fun _ => continuousAt_const)).2
  have hν : NullSingletonClass (reference β 0) := by
    change NullSingletonClass ((volume.restrict (Ioi (0 : ℝ))).withDensity _)
    infer_instance
  have hS := (continuous_endpoint_integral M hzero 0
    (fun z => (1 / 2 : ℝ) * SignType.sign (z.1 + z.2))
    (measurable_half_sign.comp (measurable_fst.add measurable_snd))
    (1 / 2) (by norm_num) (fun x t => abs_half_sign_le (x + t)) (fun x => by
      filter_upwards [(reference β 0).ae_ne (-x)] with t ht
      have hn : x + t ≠ 0 := by intro h; apply ht; linarith only [h]
      change ContinuousAt (fun u : ℝ => (1 / 2 : ℝ) * SignType.sign (u + t)) x
      have ha : ContinuousAt (fun u : ℝ => u + t) x := continuousAt_id.add_const t
      exact ContinuousAt.comp (f := fun u : ℝ => u + t)
        (g := fun u : ℝ => (1 / 2 : ℝ) * SignType.sign u) (x := x)
        (continuousAt_half_sign hn) ha)).2
  have hT := (continuous_endpoint_integral M hzero 0
    (fun z => (1 / 2 : ℝ) * SignType.sign z.2)
    (measurable_half_sign.comp measurable_snd) (1 / 2) (by norm_num)
    (fun _ t => abs_half_sign_le t)
    (fun _ => Eventually.of_forall fun _ => continuousAt_const)).2
  by_cases hk : k = 0
  · subst k
    refine ⟨hA.congr (fun x => (diagonal_zero_pairing_eq M.val ε x _).2.symm), ?_⟩
    apply hS.congr
    intro x
    simpa only [↓reduceIte, sub_zero] using (diagonal_limit_eq_sign M.val 0 x).2.2.symm
  · have hk1 : k = 1 := by omega
    subst k
    refine ⟨(hA.sub hB).congr (fun x => (diagonal_terminal_pairing_eq M.val ε x _).2.2.symm), ?_⟩
    apply (hS.sub hT).congr
    intro x
    simpa only [Pi.sub_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using
      (diagonal_limit_eq_sign M.val 1 x).2.2.symm

/-- Every deterministic spatial evaluation of the entrance kernel is
measurable; Z, `eq:multilevel-identity`. -/
theorem measurable_limitKernel {β : PositiveReal} {φ : RealMollifier}
    (k : Fin 2) (x y : ℝ) : Measurable (fun M : Model β φ.toFun => limitKernel M k x y) := by
  have hS := (measurable_endpoint_integral (β := β) (φ := φ) 0 x 0
    (fun z => (1 / 2 : ℝ) * SignType.sign (x + z.2))
    (measurable_half_sign.comp (measurable_const.add measurable_snd))
    (1 / 2) (fun _ t => abs_half_sign_le (x + t))).2
  by_cases hk : k = 0
  · subst k
    have he (M : Model β φ.toFun) : entranceProbability M 0 x y 0 =
        if y - x < 0 then 1 else 0 := by
      have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
        (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
      unfold entranceProbability
      simp only [↓reduceIte]
      by_cases h : y - x < 0
      · simp only [h, ↓reduceIte, Set.ofPred_true, measure_univ, ENNReal.toReal_one]
      · simp only [h, ↓reduceIte, Set.ofPred_false, measure_empty, ENNReal.toReal_zero]
    have ht (M : Model β φ.toFun) : terminalProbability M 0 x =
        (∫ γ, (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0) + 1 / 2 := by
      have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
        (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
      have hatom : NullSingletonClass (Q M 0 x 0) := (endpoint_atomless_provider M 0 x).2
      rw [(integral_half_sign_add (Q M 0 x 0) x).2]
      change ((Q M 0 x 0) (Ioi (-x))).toReal =
        (((Q M 0 x 0) (Ioi (-x))).toReal - 1 / 2) + 1 / 2
      ring
    have hf : (fun M : Model β φ.toFun => limitKernel M 0 x y) =
        fun M => ((∫ γ, (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0) + 1 / 2) -
          (if y - x < 0 then 1 else 0) - (if y = x then 1 / 2 else 0) := by
      funext M
      simp only [limitKernel, he, ht, and_true]
    rw [hf]
    exact ((hS.add measurable_const).sub measurable_const).sub measurable_const
  · have hk1 : k = 1 := by omega
    subst k
    have hT := (measurable_endpoint_integral (β := β) (φ := φ) 0 x 0
      (fun z => (1 / 2 : ℝ) * SignType.sign (x - y + z.2))
      (measurable_half_sign.comp (measurable_const.add measurable_snd))
      (1 / 2) (fun _ t => abs_half_sign_le (x - y + t))).2
    have he : (fun M : Model β φ.toFun => limitKernel M 1 x y) =
        fun M => (∫ γ, (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0) -
          ∫ γ, (1 / 2 : ℝ) * SignType.sign (x - y + γ) ∂Q M 0 x 0 :=
      funext fun M => (terminal_limit_eq_sign M x y).2.2
    rw [he]
    exact hS.sub hT

/-- Fixed spatial evaluations of both diagonal kernels are measurable in the
model; Z, `eq:diagonal-kernel-limit`. -/
theorem measurable_diagonal_kernels {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (k : Fin 2) (x : ℝ) :
    Measurable (fun M : Model β φ.toFun => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
      ⟨psi φ ε, pairing_integrable M ε x x k⟩) ∧
      Measurable (fun M : Model β φ.toFun => limitKernel M k x x) := by
  exact ⟨measurable_mollifiedCovarianceKernel ε k x x, measurable_limitKernel k x x⟩

/-- The diagonal compact supremum is measurable after restricting to the
common pinned polynomial-growth event; Z, `eq:diagonal-kernel-limit`. -/
theorem aemeasurable_diagonal_error {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (ε : PositiveReal) (k : Fin 2) (J : Set ℝ) :
    AEMeasurable (fun M => compactError J
      (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
        ⟨psi φ ε, pairing_integrable M ε x x k⟩)
      (fun x => limitKernel M k x x)) P := by
  apply aemeasurable_compactError
  · exact fun x => (measurable_diagonal_kernels ε k x).1.aemeasurable
  · exact fun x => (measurable_diagonal_kernels ε k x).2.aemeasurable
  · have hz : ∀ᵐ M ∂P, ∀ i : Fin 2, M.val i 0 = 0 :=
      ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
    filter_upwards [(polynomial_envelope_tail_provider P hB).1, hz] with M hm hzero
    have hc := continuous_diagonal_kernels ⟨M, hm⟩ hzero ε k
    exact ⟨hc.1.continuousOn, hc.2.continuousOn⟩

/-- Every spatial evaluation of the mollified pairing is measurable in the
model; Z, `eq:sign-kernel-convergence`. -/
theorem measurable_pairingKernel_psi {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (k : Fin 2) (x y : ℝ) :
    Measurable (fun M : Model β φ.toFun => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
      ⟨psi φ ε, pairing_integrable M ε x y k⟩) :=
  measurable_mollifiedCovarianceKernel ε k x y

/-- Fixing the upper start gives a continuous lower-start pairing section;
Z, `lem:covariance-kernel-limit`. -/
theorem continuous_pairingKernel {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hz : ∀ i, M.val.val i 0 = 0)
    (ε : PositiveReal) (k : Fin 2) (y : ℝ) :
    Continuous (fun x => pairingKernel M.val ⟨ε.val, ε.property.le⟩ k x y
      ⟨psi φ ε, pairing_integrable M.val ε x y k⟩) := by
  have hν : IsProbabilityMeasure (Q M.val ⟨ε.val, ε.property.le⟩ y k) :=
    (truncatedQ_probability_provider M.val _ y k fullCutoff (zeroTilt β)).2
  have hψ : Continuous (psi φ ε) := by rw [psi_eq_covariancePrimitive_provider]; exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ => pairingIntegrand (psi φ ε) k z.1.1 y (z.2, z.1.2)) := by
    unfold pairingIntegrand fourPoint
    split <;> fun_prop
  have hb (z : ℝ × ℝ) (η : ℝ) := pairingIntegrand_abs_le_three φ ε k z.1 y (η, z.2)
  have hi : Continuous (fun z : ℝ × ℝ => ∫ η, pairingIntegrand (psi φ ε) k z.1 y (η, z.2)
      ∂Q M.val ⟨ε.val, ε.property.le⟩ y k) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply continuousAt_of_dominated (bound := fun _ => (3 : ℝ))
    · exact Eventually.of_forall fun z => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun z => Eventually.of_forall fun η => by simpa only [Real.norm_eq_abs] using hb z η
    · exact integrable_const _
    · exact Eventually.of_forall fun η => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hbound (x γ : ℝ) : |∫ η, pairingIntegrand (psi φ ε) k x y (η, γ)
      ∂Q M.val ⟨ε.val, ε.property.le⟩ y k| ≤ 3 := by
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := Q M.val ⟨ε.val, ε.property.le⟩ y k)
        (f := fun η => pairingIntegrand (psi φ ε) k x y (η, γ)) (C := 3)
        (Eventually.of_forall fun η => by simpa only [Real.norm_eq_abs] using hb (x, γ) η)
  have he : (fun x => pairingKernel M.val ⟨ε.val, ε.property.le⟩ k x y
      ⟨psi φ ε, pairing_integrable M.val ε x y k⟩) = fun x => ∫ γ, ∫ η,
      pairingIntegrand (psi φ ε) k x y (η, γ) ∂Q M.val ⟨ε.val, ε.property.le⟩ y k
        ∂Q M.val ⟨ε.val, ε.property.le⟩ x 0 := by
    funext x
    have hμ : IsProbabilityMeasure (Q M.val ⟨ε.val, ε.property.le⟩ x 0) :=
      (truncatedQ_probability_provider M.val _ x 0 fullCutoff (zeroTilt β)).2
    exact integral_prod_symm _ (pairing_integrable M.val ε x y k)
  rw [he]
  exact (continuous_endpoint_integral M hz _ _ hi.measurable 3 (by norm_num) hbound
    (fun _ => Eventually.of_forall fun γ => (hi.comp (continuous_id.prodMk continuous_const)).continuousAt)).2

/-- Spatial changes of the base point converge in the full `L¹` total variation;
Z, `eq:spatial-TV-continuity`. -/
theorem spatial_tv_tendsto {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hz : ∀ i, M.val.val i 0 = 0) (x : ℝ) :
    (∀ u, Integrable (fun t => |density M.val 0 u 0 fullCutoff (zeroTilt β) t -
      density M.val 0 x 0 fullCutoff (zeroTilt β) t|) (reference β 0)) ∧
    Tendsto (fun u => ∫ t, |density M.val 0 u 0 fullCutoff (zeroTilt β) t -
      density M.val 0 x 0 fullCutoff (zeroTilt β) t| ∂reference β 0) (𝓝 x) (𝓝 0) := by
  let q (u t : ℝ) := density M.val 0 u 0 fullCutoff (zeroTilt β) t
  have hq (u : ℝ) := endpoint_is_probability_density M.val 0 u 0
  refine ⟨fun u => ((hq u).2.1.sub (hq x).2.1).abs, ?_⟩
  have hZ : Continuous (fun u => Z M.val 0 u 0) := (jointly_continuous_Z M hz 0).comp
    (continuous_const.prodMk (continuous_id : Continuous (fun u : ℝ => u)))
  have hpos := (partition_pos_provider M.val 0 x 0 fullCutoff (zeroTilt β)).2
  obtain ⟨A, hA, hH⟩ := hamiltonian_bounded_scale_bound M
    (Icc (x - 1) (x + 1)) isCompact_Icc 0
  let C := normalization β 0 / (Z M.val 0 x 0 / 2)
  let g (t : ℝ) := C * Real.exp (β.val * A * (1 + |t| ^ (3 / 4 : ℝ)))
  have hN : 0 < normalization β 0 := by
    simpa only [normalization, Fin.val_zero, Nat.sub_zero, pow_one] using inv_pos.mpr β.property
  have hC : 0 ≤ C := div_nonneg hN.le (half_pos hpos).le
  have hg : Integrable g (reference β 0) :=
    (integrable_reference_exp_sublinear β _ (mul_nonneg β.property.le hA.le)).const_mul C
  have he (u t : ℝ) : q u t = normalization β 0 *
      Real.exp (β.val * hamiltonian (environment M.val 0) u 0 t) / Z M.val 0 u 0 := by
    simp only [q, density, PathLaws.StationaryOneLevel.weight, fullCutoff, zeroTilt,
      zero_mul, zero_add, ENNReal.ofReal_lt_top, ↓reduceIte, mul_one]
    rfl
  have hnear : ∀ᶠ u in 𝓝 x, u ∈ Ioo (x - 1) (x + 1) ∧
      Z M.val 0 x 0 / 2 < Z M.val 0 u 0 :=
    inter_mem (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1))
      (hZ.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos)))
  have hmajor (u t : ℝ) (hu : u ∈ Icc (x - 1) (x + 1))
      (hzu : Z M.val 0 x 0 / 2 ≤ Z M.val 0 u 0) : q u t ≤ g t := by
    rw [he, div_eq_mul_inv, mul_assoc, mul_comm _ (Z M.val 0 u 0)⁻¹, ← mul_assoc]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hpos) hzu)
      hN.le) _ (Real.exp_nonneg _) hC
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hH 0 u t le_rfl hu))
      β.property.le).trans_eq (by ring)
  -- The compact spatial interval supplies one integrable density majorant.
  have ht := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ)) (fun t => g t + q x t)
    (Eventually.of_forall fun u => ((hq u).2.1.sub (hq x).2.1).abs.aestronglyMeasurable)
    (hnear.mono fun u hu => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg ((hq u).1 t),
        abs_of_nonneg ((hq x).1 t)]; exact add_le_add (hmajor u t ⟨hu.1.1.le, hu.1.2.le⟩ hu.2.le) le_rfl))
    (hg.add (hq x).2.1) (Eventually.of_forall fun t => by
      have hh : Continuous (fun u => hamiltonian (environment M.val 0) u 0 t) := by
        change Continuous (fun u => environment M.val 0 1 (u + t) +
          (environment M.val 0 0 (u + t) - environment M.val 0 0 u))
        exact ((continuous_environment M.val 0 1).comp (continuous_id.add_const t)).add
          (((continuous_environment M.val 0 0).comp (continuous_id.add_const t)).sub
            (continuous_environment M.val 0 0))
      have hc := ((Real.continuous_exp.comp (hh.const_mul β.val)).const_mul (normalization β 0)).div hZ
        (fun u => (partition_pos_provider M.val 0 u 0 fullCutoff (zeroTilt β)).2.ne')
      have hcq : ContinuousAt (fun u => q u t) x := by simp_rw [he]; exact hc.continuousAt
      simpa only [q, Pi.sub_apply, sub_self, abs_zero] using (hcq.sub_const (q x t)).abs)
  simpa only [Pi.sub_apply, integral_zero] using ht

/-- Moving a threshold costs total variation and the intervening fixed-law mass;
Z, `eq:spatial-TV-continuity`. -/
theorem moving_threshold_bound {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (u x a b : ℝ) :
    Integrable (fun t => |density M 0 u 0 fullCutoff (zeroTilt β) t -
      density M 0 x 0 fullCutoff (zeroTilt β) t|) (reference β 0) ∧
    |((Q M 0 u 0) (Ioi a)).toReal - ((Q M 0 x 0) (Ioi b)).toReal| ≤
      (∫ t, |density M 0 u 0 fullCutoff (zeroTilt β) t -
        density M 0 x 0 fullCutoff (zeroTilt β) t| ∂reference β 0) +
      ((Q M 0 x 0) (Icc (b - |a - b|) (b + |a - b|))).toReal := by
  refine ⟨((endpoint_is_probability_density M 0 u 0).2.1.sub
    (endpoint_is_probability_density M 0 x 0).2.1).abs, ?_⟩
  have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  let f (c : ℝ) := (Ioi c).indicator (fun _ : ℝ => (1 : ℝ))
  have hf (c : ℝ) : Measurable (f c) := measurable_const.indicator measurableSet_Ioi
  have hb (c t : ℝ) : |f c t| ≤ 1 := by simp only [f, indicator_apply]; split_ifs <;> norm_num
  have hi (c : ℝ) : Integrable (f c) (Q M 0 x 0) := (integrable_const 1).indicator measurableSet_Ioi
  have he (z c : ℝ) : (∫ t, f c t ∂Q M 0 z 0) = ((Q M 0 z 0) (Ioi c)).toReal :=
    integral_indicator_one measurableSet_Ioi
  have htv := (integral_density_change_bound (reference β 0) _ _ (f a)
    (endpoint_is_probability_density M 0 u 0).2.1 (endpoint_is_probability_density M 0 x 0).2.1
    (hf a).aestronglyMeasurable 1 (Eventually.of_forall (hb a))).2.2.2
  rw [← (integral_Q_eq_density M 0 u 0 (f a) (hf a) 1 (hb a)).2.2,
    ← (integral_Q_eq_density M 0 x 0 (f a) (hf a) 1 (hb a)).2.2, one_mul, he, he] at htv
  have hmove : |((Q M 0 x 0) (Ioi a)).toReal - ((Q M 0 x 0) (Ioi b)).toReal| ≤
      ((Q M 0 x 0) (Icc (b - |a - b|) (b + |a - b|))).toReal := by
    rw [← he x a, ← he x b, ← integral_sub (hi a) (hi b)]
    change |∫ t, f a t - f b t ∂Q M 0 x 0| ≤ (Q M 0 x 0).real _
    rw [← integral_indicator_one measurableSet_Icc]
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono ((hi a).sub (hi b)).abs ((integrable_const 1).indicator measurableSet_Icc)
    intro t
    simp only [Pi.sub_apply, f, indicator_apply, mem_Ioi, mem_Icc]
    obtain ⟨hl, hr⟩ := abs_le.mp (le_refl |a - b|)
    split_ifs <;> norm_num
    all_goals
      rename_i h
      exact (h ⟨by linarith, by linarith⟩).elim
  exact (abs_sub_le _ (((Q M 0 x 0) (Ioi a)).toReal) _).trans (add_le_add htv hmove)
/-- The two moving-threshold estimates at a positive-level mark;
Z, `eq:spatial-TV-continuity` and its coincidence extension. -/
theorem moving_threshold_bounds {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (u x : ℝ) :
    Integrable (fun t => |density M 0 u 0 fullCutoff (zeroTilt β) t -
      density M 0 x 0 fullCutoff (zeroTilt β) t|) (reference β 0) ∧
    (|entranceProbability M 0 u x 1 - 1| ≤
      (∫ t, |density M 0 u 0 fullCutoff (zeroTilt β) t -
        density M 0 x 0 fullCutoff (zeroTilt β) t| ∂reference β 0) +
      ((Q M 0 x 0) (Ioc 0 |u - x|)).toReal) ∧
    |terminalProbability M 0 u - terminalProbability M 0 x| ≤
      (∫ t, |density M 0 u 0 fullCutoff (zeroTilt β) t -
        density M 0 x 0 fullCutoff (zeroTilt β) t| ∂reference β 0) +
      ((Q M 0 x 0) (Icc (-x - |u - x|) (-x + |u - x|))).toReal := by
  have : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have hp := (endpoint_atomless_provider M 0 x).1
  have hp' : (Q M 0 x 0) {t | 0 < t} = 1 := by simpa only [Ioi] using hp
  have he : (Q M 0 x 0) (Icc (-|u - x|) |u - x|) = (Q M 0 x 0) (Ioc 0 |u - x|) := by
    rw [← measure_inter_conull ((prob_compl_eq_zero_iff measurableSet_Ioi).mpr hp)]
    congr 1; ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨⟨_, ht⟩, hpos⟩; exact ⟨hpos, ht⟩
    · rintro ⟨hpos, ht⟩; exact ⟨⟨by linarith [abs_nonneg (u - x)], ht⟩, hpos⟩
  have ha := moving_threshold_bound M u x (x - u) 0
  refine ⟨ha.1, ?_, ?_⟩
  · simpa only [entranceProbability, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      sub_zero, zero_sub, zero_add, abs_sub_comm x u, he, hp', ENNReal.toReal_one, Ioi] using ha.2
  · simpa only [terminalProbability, zero_sub, neg_sub_neg, abs_sub_comm x u, Ioi] using
      (moving_threshold_bound M u x (-u) (-x)).2

/-- An atomless moving tail is continuous after the spatial TV step;
Z, `eq:spatial-TV-continuity`. -/
theorem continuous_tail_probability {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hz : ∀ i, M.val.val i 0 = 0) (z : ℝ) :
    Continuous (fun u => ((Q M.val 0 u 0) (Ioi (z - u))).toReal) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have : IsProbabilityMeasure (Q M.val 0 x 0) :=
    (truncatedQ_probability_provider M.val 0 x 0 fullCutoff (zeroTilt β)).2
  have : NullSingletonClass (Q M.val 0 x 0) := (endpoint_atomless_provider M.val 0 x).2
  have hδ : Tendsto (fun u : ℝ => |(z - u) - (z - x)|) (𝓝 x) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => z - u) x := continuousAt_const.sub continuousAt_id
    simpa only [sub_self, abs_zero] using (hc.sub_const (z - x)).abs
  have hsmall := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    ((tendsto_measure_Icc (Q M.val 0 x 0) (z - x)).comp hδ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using squeeze_zero (fun _ => abs_nonneg _)
    (fun u => (moving_threshold_bound M.val u x (z - u) (z - x)).2)
    (by simpa only [Function.comp_def, ENNReal.toReal_zero, add_zero] using (spatial_tv_tendsto M hz x).2.add hsmall)

/-- The limiting kernel is continuous wherever level-zero marks are excluded,
including every terminal-level coincidence; Z, `eq:spatial-TV-continuity`. -/
theorem continuousAt_limitKernel {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hz : ∀ i, M.val.val i 0 = 0)
    (k : Fin 2) (y x : ℝ) (hx : k = 0 → x ≠ y) :
    ContinuousAt (fun u => limitKernel M.val k u y) x := by
  have hT : Continuous (fun u => terminalProbability M.val 0 u) :=
    by simpa only [terminalProbability, zero_sub, Ioi] using continuous_tail_probability M hz 0
  by_cases hk : k = 0
  · subst k
    rcases lt_or_gt_of_ne (hx rfl) with hleft | hright
    · apply hT.continuousAt.congr
      filter_upwards [gt_mem_nhds hleft] with u hu
      simp only [limitKernel, entranceProbability, ↓reduceIte,
        show ¬y - u < 0 by linarith only [hu], Set.ofPred_false, measure_empty,
        ENNReal.toReal_zero, hu.ne', false_and, sub_zero]
    · apply (hT.sub (continuous_const (y := (1 : ℝ)))).continuousAt.congr
      filter_upwards [lt_mem_nhds hright] with u hu
      have : IsProbabilityMeasure (Q M.val 0 u 0) :=
        (truncatedQ_probability_provider M.val 0 u 0 fullCutoff (zeroTilt β)).2
      change terminalProbability M.val 0 u - 1 = limitKernel M.val 0 u y
      simp only [limitKernel, entranceProbability, ↓reduceIte,
        show y - u < 0 by linarith only [hu], Set.ofPred_true, measure_univ,
        ENNReal.toReal_one, hu.ne, false_and, sub_zero]
  · obtain rfl : k = 1 := by omega
    have heq : (fun u => limitKernel M.val 1 u y) = fun u =>
        terminalProbability M.val 0 u - ((Q M.val 0 u 0) (Ioi (y - u))).toReal := by
      funext u
      simp only [limitKernel, entranceProbability, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, and_false, sub_zero, Ioi]
    rw [heq]
    exact (hT.sub (continuous_tail_probability M hz y)).continuousAt

/-- Restricting pointwise continuity gives the compact-error interface;
Z, `eq:spatial-TV-continuity`, `eq:off-diagonal-kernel-limit`. -/
theorem continuousOn_limitKernel {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hz : ∀ i, M.val.val i 0 = 0)
    (k : Fin 2) (y : ℝ) (I : Set ℝ) (hIy : y ∉ I) :
    ContinuousOn (fun x => limitKernel M.val k x y) I := by
  exact fun x hx => (continuousAt_limitKernel M hz k y x (fun _ he => hIy (he ▸ hx))).continuousWithinAt

/-- The compact error away from the marked start is measurable on the common
pinned polynomial-growth event; Z, `eq:off-diagonal-kernel-limit`. -/
theorem aemeasurable_off_error {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (ε : PositiveReal) (k : Fin 2) (y : ℝ) (I : Set ℝ) (hIy : y ∉ I) :
    AEMeasurable (fun M => compactError I
      (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
        ⟨psi φ ε, pairing_integrable M ε x y k⟩)
      (fun x => limitKernel M k x y)) P := by
  apply aemeasurable_compactError
  · exact fun x => (measurable_pairingKernel_psi ε k x y).aemeasurable
  · exact fun x => (measurable_limitKernel k x y).aemeasurable
  · have hz : ∀ᵐ M ∂P, ∀ i : Fin 2, M.val i 0 = 0 :=
      ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
    filter_upwards [(polynomial_envelope_tail_provider P hB).1, hz] with M hm hzero
    exact ⟨(continuous_pairingKernel ⟨M, hm⟩ hzero ε k y).continuousOn,
      continuousOn_limitKernel ⟨M, hm⟩ hzero k y I hIy⟩

/-- A shift of a set of vertices contracts the coordinate derivatives;
Z, `eq:horizontal-telescoping` and `eq:vertical-telescoping`. -/
theorem vertex_shift_derivative {n : ℕ} (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ)
    (S : Finset (Fin n)) (hf : DifferentiableAt ℝ f v) (g : ℝ → ℝ) (b : ℝ)
    (hg : HasDerivAt g b 0)
    (hshift : ∀ t, f (v + t • ∑ r ∈ S, Pi.single r (1 : ℝ)) = g t) :
    (∑ r ∈ S, fderiv ℝ f v (Pi.single r 1)) = b := by
  have hline : HasDerivAt (fun t : ℝ => v + t • ∑ r ∈ S, Pi.single r (1 : ℝ))
      (∑ r ∈ S, Pi.single r (1 : ℝ)) 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (∑ r ∈ S, Pi.single r (1 : ℝ))).const_add v
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp only [zero_smul, add_zero])
  have heq : (fun t => f (v + t • ∑ r ∈ S, Pi.single r (1 : ℝ))) = g := funext hshift
  change HasDerivAt (fun t => f (v + t • ∑ r ∈ S, Pi.single r (1 : ℝ)))
    ((fderiv ℝ f v) (∑ r ∈ S, Pi.single r (1 : ℝ))) 0 at hcomp
  rw [heq] at hcomp
  simpa only [map_sum] using hcomp.unique hg
/-- The common terminal coefficient cancels, leaving the horizontal
prefix contraction; Z, `eq:total-derivative-zero`, `eq:global-Gaussian-Stein`. -/
theorem vertex_gaussian_contraction {n : ℕ} (d : Fin n → ℝ) (S : Finset (Fin n))
    (T X : ℝ) (htotal : ∑ r, d r = 0) (hprefix : -(∑ r ∈ S, d r) = X) :
    (∑ r, d r * (T - if r ∈ S then 1 else 0)) = X := by
  classical
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    ← Finset.sum_mul, htotal, zero_mul, zero_sub]
  simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using hprefix
/-- The two corner prefix shifts determine both half-weight contractions;
Z, `eq:corner-derivative` and `eq:corner-telescoping`. -/
theorem vertex_corner_contractions {n : ℕ} (d : Fin n → ℝ) (ℓ : Fin n)
    (β g dg dx : ℝ) (hv : (∑ r ∈ Finset.Iio ℓ, d r) = β * g * dg)
    (hh : -(∑ r ∈ Finset.Iic ℓ, d r) = dx) :
    (1 / 2 : ℝ) * d ℓ = -(β / 2) * g * dg - (1 / 2) * dx ∧
    -(∑ r ∈ Finset.Iio ℓ, d r) - (1 / 2) * d ℓ =
      -(β / 2) * g * dg + (1 / 2) * dx := by
  have hs := Finset.sum_Iio_add_eq_sum_Iic (f := d) ℓ
  constructor <;> linarith only [hv, hh, hs]

end KPZHorizon.Zhang
