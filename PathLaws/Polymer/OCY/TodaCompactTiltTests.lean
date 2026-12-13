module

public import PathLaws.Polymer.OCY.TodaDoobInteriorTopBridge
public import PathLaws.Polymer.OCY.TodaDoobWeightedComparison
public import PathLaws.Polymer.OCY.TodaRowLiftLocalizedStep
public import PathLaws.Provider.KM.OCYGibbs.OcyFirstCurveDominatesFreeBridgeAux

/-! Finite-start OCY tests for the normalized top bridge on a compact window. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ContDiff BoundedContinuousFunction

namespace PathLaws.Polymer.OCY

/-- Corwin–Hammond, `NeilGibbsprop` and `RNFKeqn`, on the corrected window
`[a,b]`: the indicator sum over all lower coordinates is the subtype-indexed
top-bond potential used in `exists_smooth_whittaker_doob_interior_top_bridge`. -/
theorem top_bond_indicator_sum {N : ℕ} {a b : ℝ}
    (L : Fin N → C(Icc a b, ℝ)) (p : C(Icc a b, ℝ)) (s : Icc a b) :
    (∑ i : Fin N, if i.val = 0 then Real.exp (L i s - p s) else 0) =
      ∑ i : {i : Fin N // i.val = 0}, Real.exp (L i.1 s - p s) := by
  classical
  -- Restrict the finite sum to precisely the indices selected by the indicator.
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_subtype, Finset.mem_univ]

/-- The normalization in `exists_smooth_whittaker_doob_interior_top_bridge`
gives the literal weighted ratio in Corwin–Hammond, `RNFKeqn`, on `[a,b]`. -/
theorem normalized_tilt_integral {E : Type*} [MeasurableSpace E]
    (F : Measure E) (ρ f : E → ℝ) (hρm : Measurable ρ)
    (hρp : ∀ p, 0 ≤ ρ p) (hρi : Integrable ρ F)
    (hρfi : Integrable (fun p => ρ p * f p) F)
    (hZ : 0 < ∫ p, ρ p ∂F)
    (hfi : Integrable f ((ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
      F.withDensity (fun p => ENNReal.ofReal (ρ p)))) :
    Integrable ρ F ∧ Integrable (fun p => ρ p * f p) F ∧
      Integrable f ((ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
        F.withDensity (fun p => ENNReal.ofReal (ρ p))) ∧
      (∫ p, f p ∂((ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
        F.withDensity (fun p => ENNReal.ofReal (ρ p)))) =
      (∫ p, ρ p * f p ∂F) / (∫ p, ρ p ∂F) := by
  refine ⟨hρi, hρfi, hfi, ?_⟩
  -- Rewrite the normalized density as a real-valued weighted integral.
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    hρm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul]
  rw [div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change (ENNReal.ofReal (ρ p)).toReal * f p = ρ p * f p
    rw [ENNReal.toReal_ofReal (hρp p)]

-- Bounded tests may be integrated against the normalized section and its weight.
private theorem bounded_normalized_tilt {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (F B : Measure E)
    (ρ : E → ℝ) (f : E →ᵇ ℝ) (hρm : Measurable ρ)
    (hρp : ∀ p, 0 ≤ ρ p) (hρi : Integrable ρ F)
    (hZ : 0 < ∫ p, ρ p ∂F) (hfB : Integrable f B)
    (hB : B = (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
      F.withDensity (fun p => ENNReal.ofReal (ρ p))) :
    Integrable ρ F ∧ Integrable (fun p => ρ p * f p) F ∧
      (∫ p, f p ∂B) = (∫ p, ρ p * f p ∂F) / (∫ p, ρ p ∂F) := by
  -- The supplied weight integrability and bounded test give an integrable product.
  have hprod : Integrable (fun p => ρ p * f p) F := by
    have h := hρi.bdd_mul (c := ‖f‖) f.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun p => f.norm_coe_le_norm p)
    simpa only [mul_comm] using h
  -- The density formula supplies the ratio with its positive normalizer.
  have hfi : Integrable f ((ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
      F.withDensity (fun p => ENNReal.ofReal (ρ p))) := by rw [← hB]; exact hfB
  refine ⟨hρi, hprod, ?_⟩
  rw [hB]
  exact (normalized_tilt_integral F ρ f hρm hρp hρi hprod hZ hfi).2.2.2

-- Apply the normalized section formula after the observation has been reduced.
private theorem kernel_section_ratio {A D E : Type*} [MeasurableSpace A]
    [MeasurableSpace D] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (F : D → Measure E)
    (ρ : D → E → ℝ) (hρm : Measurable (Function.uncurry ρ))
    (hρb : ∀ d p, 0 < ρ d p ∧ ρ d p ≤ 1)
    (B : Kernel D E) (C : Kernel A E) [IsMarkovKernel C] (M : A → D)
    (hBa : ∀ d, Integrable (ρ d) (F d) ∧ 0 < ∫ p, ρ d p ∂F d ∧
      B d = (ENNReal.ofReal (∫ p, ρ d p ∂F d))⁻¹ •
        (F d).withDensity (fun p => ENNReal.ofReal (ρ d p)))
    (hCM : ∀ o, C o = B (M o)) (f : E →ᵇ ℝ) (o : A) :
    Integrable f (C o) ∧ Integrable (fun p => ρ (M o) p * f p) (F (M o)) ∧
      (∫ p, f p ∂C o) = (∫ p, ρ (M o) p * f p ∂F (M o)) /
        (∫ p, ρ (M o) p ∂F (M o)) := by
  -- Restrict joint measurability to the observed section and use its normalizer.
  have hm : Measurable (ρ (M o)) := hρm.comp (measurable_const.prodMk measurable_id)
  have hfC : Integrable f (C o) := f.integrable _
  have hf : Integrable f (B (M o)) := by rw [← hCM o]; exact hfC
  have hb := hBa (M o)
  have hr := bounded_normalized_tilt (F (M o)) (B (M o)) (ρ (M o)) f hm
    (fun p => (hρb (M o) p).1.le) hb.1 hb.2.1 hf hb.2.2
  -- The observation kernel and the reduced kernel are the same section.
  exact ⟨hfC, hr.2.1, by rw [hCM o]; exact hr.2.2⟩

/-- Corwin–Hammond, `NeilGibbsprop` and `RNFKeqn` on the corrected interval
`[a,b]`: bounded exterior and interior tests obey the finite-start pair-test
identity for the conditional top-bridge kernel of
`exists_smooth_whittaker_doob_interior_top_bridge`. -/
theorem exists_finite_start_top_bridge_pair_test (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittaker_value N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        ∀ (x : TodaState N) (t a b : ℝ≥0) (_hab : a < b) (hbt : b ≤ t),
          let R := fun (w : InputPaths N) =>
            Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal)))) *
              ψ (fun i => x i + w i t) / ψ x
          let Q := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R w))
          let S := fun (w : InputPaths N) => fun i => brownianSegment t (x i) (w i)
          let O := fun w => compactRowExterior t a b (S w)
          let U := fun w => compactRowTopSegment t a b hbt (S w)
          let E := C(Icc (a : ℝ) (b : ℝ), ℝ)
          let D := (ℝ × ℝ) × ({i : Fin N // i.1 = 0} → E)
          let M := fun o : C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
              (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) =>
            ((o.1 ⟨a, Or.inl le_rfl, _hab.le.trans hbt⟩, o.1 ⟨b, Or.inr le_rfl, hbt⟩),
              fun i => ⟨fun s => o.2 i.1 ⟨s.1, a.coe_nonneg.trans s.2.1,
                s.2.2.trans (show (b : ℝ) ≤ t from hbt)⟩, by fun_prop⟩)
          let ρ := fun (d : D) (p : E) => Real.exp (-(∫ s : Icc (a : ℝ) (b : ℝ),
            ∑ i : {i : Fin N // i.1 = 0}, Real.exp (d.2 i s - p s)
              ∂volume.comap Subtype.val))
          let F := fun d : D => (brownianBridgeLaw (show (a : ℝ) < b from _hab)
            d.1.1 d.1.2 W : Measure E)
          (∀ w : InputPaths N, IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ d : D, ∀ p : E, Integrable (fun s : Icc (a : ℝ) (b : ℝ) =>
            ∑ i : {i : Fin N // i.1 = 0}, Real.exp (d.2 i s - p s))
              (volume.comap Subtype.val)) ∧
          Measurable (Function.uncurry ρ) ∧ (∀ d p, 0 < ρ d p ∧ ρ d p ≤ 1) ∧
          ∃ hQ : IsProbabilityMeasure Q, letI := hQ
            ∃ B : Kernel D E, IsMarkovKernel B ∧
              (∀ d, Integrable (ρ d) (F d) ∧ 0 < ∫ p, ρ d p ∂F d ∧
                B d = (ENNReal.ofReal (∫ p, ρ d p ∂F d))⁻¹ •
                  (F d).withDensity (fun p => ENNReal.ofReal (ρ d p))) ∧
            ∃ C : Kernel (C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
                (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)))
                C(Icc (a : ℝ) (b : ℝ), ℝ), IsMarkovKernel C ∧
              (∀ o, C o = B (M o)) ∧
              ∀ (g : (C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
                  (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ))) →ᵇ ℝ)
                (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ),
                (∀ o, Integrable f (C o)) ∧
                (∀ o, Integrable (fun p => ρ (M o) p * f p) (F (M o))) ∧
                (∀ o, (∫ p, f p ∂C o) =
                  (∫ p, ρ (M o) p * f p ∂F (M o)) /
                    (∫ p, ρ (M o) p ∂F (M o))) ∧
                Integrable (fun w => g (O w) * f (U w)) Q ∧
                Integrable (fun o => g o * ∫ p, f p ∂C o) (Q.map O) ∧
                (∫ w, g (O w) * f (U w) ∂Q) =
                  ∫ o, g o * (∫ p, f p ∂C o) ∂Q.map O := by
  classical
  -- Use the same Whittaker witness and joint law at every finite start.
  obtain ⟨ψ, hs, hψ, hbridge⟩ := exists_smooth_whittaker_doob_interior_top_bridge N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW x t a b hab hbt R Q S O U E D M ρ F
  obtain ⟨hcert, K, _, _, hlocal⟩ := hbridge W hW
  obtain ⟨hpot, hρm, hρb, hQ, B, hB, hBa, C, hC, hCM, hY, hJ, hMJ, hcond, hmin⟩ :=
    hlocal x t a b hab hbt
  change Measurable (Function.uncurry ρ) at hρm
  change (∀ d p, 0 < ρ d p ∧ ρ d p ≤ 1) at hρb
  change (∀ d, Integrable (ρ d) (F d) ∧ 0 < ∫ p, ρ d p ∂F d ∧
    B d = (ENNReal.ofReal (∫ p, ρ d p ∂F d))⁻¹ •
      (F d).withDensity (fun p => ENNReal.ofReal (ρ d p))) at hBa
  change (∀ o, C o = B (M o)) at hCM
  have := hQ
  have := hC
  have hS : Continuous S := by
    apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : InputPaths N × Icc (0 : ℝ) (t : ℝ) =>
      x i + p.1 i ⟨p.2.1, p.2.2.1⟩)
    fun_prop
  have hO : Measurable O := ((continuous_compactRowExterior t a b).comp hS).measurable
  have hU : Measurable U := ((continuous_compactRowTopSegment t a b hbt).comp hS).measurable
  -- The row readouts agree pointwise with the observations in the joint law.
  have hObs (w : InputPaths N) := compactRow_observations_brownianInput t a b hbt x w
  have hJ' : Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C := by
    simpa only [O, U, S, (show (fun w => compactRowExterior t a b
      (fun i => brownianSegment t (x i) (w i))) = _ from funext fun w => (hObs w).1),
      (show (fun w => compactRowTopSegment t a b hbt
      (fun i => brownianSegment t (x i) (w i))) = _ from funext fun w => (hObs w).2)] using hJ
  refine ⟨fun w => ((hcert x t).1 w).2, hpot, hρm, hρb, hQ, B, hB, hBa, C, hC, hCM, ?_⟩
  intro g f
  clear hbridge hlocal hpot hY hJ hMJ hcond hmin hObs hS
  -- Apply bounded pair-test Fubini to the accepted joint input law.
  let H : ((C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) ×
      (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ))) × C(Icc (a : ℝ) (b : ℝ), ℝ)) → ℝ :=
    fun p => g p.1 * f p.2
  have hHm : Measurable H := (g.continuous.measurable.comp measurable_fst).mul
    (f.continuous.measurable.comp measurable_snd)
  have hHb (p) : ‖H p‖ ≤ ‖g‖ * ‖f‖ := by
    dsimp only [H]
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm p.1) (f.norm_coe_le_norm p.2)
      (norm_nonneg _) (norm_nonneg _)
  obtain ⟨hi, _, ho, he⟩ := localized_step_pair_test Q (Q.map O) C O U hO hU hJ'
    H hHm (‖g‖ * ‖f‖) hHb
  -- Pull the exterior value out of each kernel integral.
  have hsection (o) : (∫ p, H (o, p) ∂C o) = g o * ∫ p, f p ∂C o := by
    change (∫ p, g o * f p ∂C o) = _
    rw [integral_const_mul]
  -- Each kernel section has the weighted-ratio representation.
  have hratio (o) : Integrable f (C o) ∧ Integrable (fun p => ρ (M o) p * f p) (F (M o)) ∧
      (∫ p, f p ∂C o) = (∫ p, ρ (M o) p * f p ∂F (M o)) /
        (∫ p, ρ (M o) p ∂F (M o)) := by
    exact kernel_section_ratio F ρ hρm hρb B C M hBa hCM f o
  exact ⟨fun o => (hratio o).1, fun o => (hratio o).2.1,
    fun o => (hratio o).2.2, hi, by simpa only [hsection] using ho,
    by simpa only [hsection] using he⟩

-- The reduced bridge data read the two top endpoints and all active lower bonds.
private def compactBridgeData {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
    (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    (ℝ × ℝ) × ({i : Fin N // i.val = 0} → C(Icc (a : ℝ) (b : ℝ), ℝ)) :=
  ((p ⟨a, hδa, hab.trans hbH⟩ 0, p ⟨b, hδa.trans hab, hbH⟩ 0),
    fun i => ⟨fun s => p ⟨s.1, hδa.trans s.2.1, s.2.2.trans hbH⟩ i.1.succ,
      by fun_prop⟩)

-- Restricting and evaluating a compact path gives continuous bridge data.
private theorem continuous_compactBridgeData {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
    (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H) :
    Continuous (@compactBridgeData N H a b δ hδa hab hbH) := by
  -- Use fixed-time evaluation for the endpoints and joint evaluation for the lower profiles.
  apply Continuous.prodMk
  · exact ((continuous_apply 0).comp (continuous_eval_const _)).prodMk
      ((continuous_apply 0).comp (continuous_eval_const _))
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) × Icc (a : ℝ) (b : ℝ) =>
      q.1 ⟨q.2.1, hδa.trans q.2.2.1, q.2.2.2.trans hbH⟩ i.1.succ)
    fun_prop

-- The compact readout and the finite exterior use the same unaltered window.
private theorem compactBridgeData_entrance {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
    (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H) (hδ : 0 ≤ δ)
    (p : C(Iic H, EuclideanSpace ℝ (Fin (N + 1)))) :
    compactBridgeData hδa hab hbH (entranceCompactPath N H δ p) =
      (let o := compactRowExterior H a b (compactEuclideanRowCoordinates H p)
       ((o.1 ⟨a, Or.inl le_rfl, hab.trans hbH⟩, o.1 ⟨b, Or.inr le_rfl, hbH⟩),
         fun i : {i : Fin N // i.val = 0} =>
           (⟨fun s => o.2 i.1 ⟨s.1, a.coe_nonneg.trans s.2.1,
             s.2.2.trans (show (b : ℝ) ≤ H from hbH)⟩, by fun_prop⟩ :
             C(Icc (a : ℝ) (b : ℝ), ℝ)))) := by
  -- Every time in the window is fixed by the entrance clamp.
  have ht (s : Icc (a : ℝ) (b : ℝ)) : RowLiftAux.rowClamp H s.1 =
      (⟨⟨s.1, a.coe_nonneg.trans s.2.1⟩, s.2.2.trans hbH⟩ : Iic H) := by
    apply Subtype.ext
    apply NNReal.eq
    exact rowClamp_elapsed H s.1 (hδ.trans (hδa.trans s.2.1)) (s.2.2.trans hbH)
  -- Apply the time equality at both endpoints and throughout each lower segment.
  apply Prod.ext
  · apply Prod.ext
    · change p (RowLiftAux.rowClamp H a) 0 = p ⟨a, hab.trans hbH⟩ 0
      rw [ht ⟨a, le_rfl, hab⟩]
      apply congrArg (fun u : Iic H => p u 0)
      apply Subtype.ext
      apply NNReal.eq
      rfl
    · change p (RowLiftAux.rowClamp H b) 0 = p ⟨b, hbH⟩ 0
      rw [ht ⟨b, hab, le_rfl⟩]
      apply congrArg (fun u : Iic H => p u 0)
      apply Subtype.ext
      apply NNReal.eq
      rfl
  · funext i
    ext s
    change p (RowLiftAux.rowClamp H s.1) i.1.succ =
      p ⟨⟨s.1, a.coe_nonneg.trans s.2.1⟩, s.2.2.trans hbH⟩ i.1.succ
    rw [ht s]

-- Integrating the pointwise indicator identity preserves the window weight.
private theorem top_bond_indicator_weight {N : ℕ} {a b : ℝ}
    (L : Fin N → C(Icc a b, ℝ)) (z : C(Icc a b, ℝ))
    (hV : Integrable (fun s : Icc a b =>
      ∑ i : {i : Fin N // i.val = 0}, Real.exp (L i.1 s - z s))
        (volume.comap Subtype.val)) :
    Integrable (fun s : Icc a b =>
      ∑ i : Fin N, if i.val = 0 then Real.exp (L i s - z s) else 0)
        (volume.comap Subtype.val) ∧
    Real.exp (-(∫ s : Icc a b,
      ∑ i : Fin N, if i.val = 0 then Real.exp (L i s - z s) else 0
        ∂volume.comap Subtype.val)) =
    Real.exp (-(∫ s : Icc a b,
      ∑ i : {i : Fin N // i.val = 0}, Real.exp (L i.1 s - z s)
        ∂volume.comap Subtype.val)) := by
  -- Rewrite the potential as a function before integrating it.
  have hsum := funext (top_bond_indicator_sum L z)
  rw [hsum]
  exact ⟨hV, rfl⟩

/-- Corwin–Hammond, `NeilGibbsprop` and `RNFKeqn` on the corrected interval
`[a,b]`: the finite-start Whittaker–Doob law on the compact window agrees,
when tested against the clamped exterior, with the normalized top bridge
tilted by the adjacent bond. -/
theorem exists_compact_entrance_top_bridge_test (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittaker_value N x (ψ x)) ∧
      ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        ∀ (x : TodaState N) (H a b : ℝ≥0) (δ : ℝ)
          (_hδ : 0 < δ) (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H),
          let R := fun (w : InputPaths N) =>
            Real.exp (-(∫ s : ℝ in 0..(H : ℝ), ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal)))) *
              ψ (fun i => x i + w i H) / ψ x
          let Q := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R w))
          let M := Q.map (fun w => entranceCompactPath N H δ (compactEuclideanBrownianInput H x w))
          let L := fun (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) (i : Fin N) =>
            (⟨fun s : Icc (a : ℝ) (b : ℝ) =>
              p ⟨s.1, hδa.trans s.2.1, s.2.2.trans hbH⟩ i.succ, by fun_prop⟩ :
                C(Icc (a : ℝ) (b : ℝ), ℝ))
          let V := fun p z (s : Icc (a : ℝ) (b : ℝ)) =>
            ∑ i : Fin N, if i.val = 0 then Real.exp (L p i s - z s) else 0
          let ρ := fun p z => Real.exp (-(∫ s, V p z s ∂volume.comap Subtype.val))
          let F := fun p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) =>
            (brownianBridgeLaw (show (a : ℝ) < b from hab)
              (p ⟨a, hδa, hab.le.trans hbH⟩ 0) (p ⟨b, hδa.trans hab.le, hbH⟩ 0) W :
                Measure C(Icc (a : ℝ) (b : ℝ), ℝ))
          (∀ w : InputPaths N, IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (H : ℝ)) ∧
          (∀ p z, Integrable (V p z) (volume.comap Subtype.val)) ∧
          ∀ (g : ExteriorPaths N a b →ᵇ ℝ) (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ),
            (∀ p, Integrable (ρ p) (F p) ∧
              Integrable (fun z => ρ p z * f z) (F p) ∧ 0 < ∫ z, ρ p z ∂F p) ∧
            Integrable (fun p => g (compactClampedExterior hδa hab.le hbH p) *
              f (compactInterior hδa hbH p)) M ∧
            Integrable (fun p => g (compactClampedExterior hδa hab.le hbH p) *
              ((∫ z, ρ p z * f z ∂F p) / (∫ z, ρ p z ∂F p))) M ∧
            (∫ p, g (compactClampedExterior hδa hab.le hbH p) *
              f (compactInterior hδa hbH p) ∂M) =
            ∫ p, g (compactClampedExterior hδa hab.le hbH p) *
              ((∫ z, ρ p z * f z ∂F p) / (∫ z, ρ p z ∂F p)) ∂M := by
  classical
  -- Keep the finite-start witness and conditional kernels under the literal density.
  obtain ⟨ψ, hs, hψ, hfinite⟩ := exists_finite_start_top_bridge_pair_test N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW x H a b δ hδ hδa hab hbH R Q M L V ρ F
  obtain ⟨hinterval, hpot, hρm, hρb, _, B, hB, hBa, C, _, _, htests⟩ :=
    hfinite W hW x H a b hab hbH
  clear hfinite
  let E := C(Icc (a : ℝ) (b : ℝ), ℝ)
  let A := C(↥((Iic a ∪ Ici b) ∩ Iic H), ℝ) × (Fin N → C(Icc (0 : ℝ) (H : ℝ), ℝ))
  let D := (ℝ × ℝ) × ({i : Fin N // i.val = 0} → E)
  let X := C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)
  let S := compactEuclideanBrownianInput H x
  let P : InputPaths N → X := fun w => entranceCompactPath N H δ (S w)
  let O : InputPaths N → A := fun w =>
    compactRowExterior H a b (compactEuclideanRowCoordinates H (S w))
  let U : InputPaths N → E := fun w =>
    compactRowTopSegment H a b hbH (compactEuclideanRowCoordinates H (S w))
  let r : A → D := fun (o : C(↥((Iic a ∪ Ici b) ∩ Iic H), ℝ) ×
      (Fin N → C(Icc (0 : ℝ) (H : ℝ), ℝ))) =>
    ((o.1 ⟨a, Or.inl le_rfl, hab.le.trans hbH⟩, o.1 ⟨b, Or.inr le_rfl, hbH⟩),
      fun i => ⟨fun s => o.2 i.1 ⟨s.1, a.coe_nonneg.trans s.2.1,
        s.2.2.trans (show (b : ℝ) ≤ H from hbH)⟩, by fun_prop⟩)
  let d : X → D := compactBridgeData hδa hab.le hbH
  let V₀ : D → E → Icc (a : ℝ) (b : ℝ) → ℝ := fun k z s =>
    ∑ i : {i : Fin N // i.val = 0}, Real.exp (k.2 i s - z s)
  let ρ₀ : D → E → ℝ := fun k z =>
    Real.exp (-(∫ s, V₀ k z s ∂volume.comap Subtype.val))
  let F₀ : D → Measure E := fun k =>
    (brownianBridgeLaw (show (a : ℝ) < b from hab) k.1.1 k.1.2 W : Measure E)
  change (∀ k z, Integrable (V₀ k z) (volume.comap Subtype.val)) at hpot
  change Measurable (Function.uncurry ρ₀) at hρm
  change (∀ k z, 0 < ρ₀ k z ∧ ρ₀ k z ≤ 1) at hρb
  change (∀ k, Integrable (ρ₀ k) (F₀ k) ∧ 0 < ∫ z, ρ₀ k z ∂F₀ k ∧
    B k = (ENNReal.ofReal (∫ z, ρ₀ k z ∂F₀ k))⁻¹ •
      (F₀ k).withDensity (fun z => ENNReal.ofReal (ρ₀ k z))) at hBa
  -- The indicator potential and bridge law on a compact path use the reduced data.
  have hVρ (p : X) (z : E) : Integrable (V p z) (volume.comap Subtype.val) ∧
      ρ p z = ρ₀ (d p) z :=
    top_bond_indicator_weight (L p) z (hpot (d p) z)
  have hρeq (p : X) : ρ p = ρ₀ (d p) := funext fun z => (hVρ p z).2
  have hFeq (p : X) : F p = F₀ (d p) := rfl
  refine ⟨hinterval, fun p z => (hVρ p z).1, ?_⟩
  intro g f
  have := hB
  let G : A →ᵇ ℝ := g.compContinuous ⟨finiteClampedExterior hδa hab.le hbH hδ.le,
    continuous_finiteClampedExterior hδa hab.le hbH hδ.le⟩
  obtain ⟨_, _, hratio, hleft, hright, heq⟩ := htests G f
  change (∀ o : A, (∫ z, f z ∂C o) =
    (∫ z, ρ₀ (r o) z * f z ∂F₀ (r o)) / (∫ z, ρ₀ (r o) z ∂F₀ (r o))) at hratio
  change Integrable (fun w => G (O w) * f (U w)) Q at hleft
  change Integrable (fun o => G o * ∫ z, f z ∂C o) (Q.map O) at hright
  change (∫ w, G (O w) * f (U w) ∂Q) =
    (∫ o, G o * (∫ z, f z ∂C o) ∂Q.map O) at heq
  clear htests
  -- The checked normalization supplies the same ratio for each compact path.
  let T : X → ℝ := fun p => (∫ z, ρ p z * f z ∂F p) / (∫ z, ρ p z ∂F p)
  have hsection (p : X) : Integrable (ρ p) (F p) ∧
      Integrable (fun z => ρ p z * f z) (F p) ∧ 0 < ∫ z, ρ p z ∂F p ∧
      (∫ z, f z ∂B (d p)) = T p := by
    have h := hBa (d p)
    have hnorm := kernel_section_ratio F₀ ρ₀ hρm hρb
      B B id hBa (fun _ => rfl) f (d p)
    dsimp only [T]
    rw [hρeq p, hFeq p]
    exact ⟨h.1, hnorm.2.1, h.2.1, hnorm.2.2⟩
  -- On input paths the endpoints, lower profiles, exterior and interior agree.
  have hd (w : InputPaths N) : d (P w) = r (O w) :=
    compactBridgeData_entrance hδa hab.le hbH hδ.le (S w)
  have hG (w : InputPaths N) : G (O w) = g (compactClampedExterior hδa hab.le hbH (P w)) :=
    congrArg (fun o => g o) (finiteClampedExterior_entranceCompactPath hδa hab.le hbH hδ.le (S w))
  have hU (w : InputPaths N) : compactInterior hδa hbH (P w) = U w :=
    compactInterior_entranceCompactPath hδa hbH hδ.le (S w)
  have hT (w : InputPaths N) : (∫ z, f z ∂C (O w)) = T (P w) := by
    dsimp only [T]
    rw [hρeq (P w), hFeq (P w), hd w]
    exact hratio (O w)
  let J : X → ℝ := fun p =>
    g (compactClampedExterior hδa hab.le hbH p) * f (compactInterior hδa hbH p)
  let K : X → ℝ := fun p => g (compactClampedExterior hδa hab.le hbH p) * T p
  let K₀ : A → ℝ := fun o => G o * ∫ z, f z ∂C o
  have hJcomp : J ∘ P = fun w => G (O w) * f (U w) := by
    funext w
    exact congrArg₂ (· * ·) (hG w).symm (congrArg (fun z => f z) (hU w))
  have hKcomp : K ∘ P = K₀ ∘ O := by
    funext w
    exact congrArg₂ (· * ·) (hG w).symm (hT w).symm
  -- Kernel integration gives measurability of the ratio without using continuity of it.
  have hg : Measurable (fun p : X => g (compactClampedExterior hδa hab.le hbH p)) :=
    (g.continuous.comp (continuous_compactClampedExterior hδa hab.le hbH)).measurable
  have hJm : Measurable J := hg.mul
    (f.continuous.measurable.comp (continuous_compactInterior hδa hbH).measurable)
  have hTm : Measurable T := by
    have hBf : Measurable (fun k : D => ∫ z, f z ∂B k) :=
      (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := B)).measurable
    have he : T = (fun k : D => ∫ z, f z ∂B k) ∘ d :=
      funext fun p => (hsection p).2.2.2.symm
    rw [he]
    exact hBf.comp (continuous_compactBridgeData hδa hab.le hbH).measurable
  have hKm : Measurable K := hg.mul hTm
  have hP : Measurable P := (measurable_entranceCompactPath N H δ).comp
    (continuous_compactEuclideanBrownianInput H x).measurable
  have hO : Measurable O := (continuous_compactRowExterior H a b).measurable.comp
    ((continuous_compactEuclideanRowCoordinates H).measurable.comp
      (continuous_compactEuclideanBrownianInput H x).measurable)
  -- Pull the exterior integral to the input space and push both tests to the compact law.
  change Integrable K₀ (Q.map O) at hright
  refine ⟨fun p => ⟨(hsection p).1, (hsection p).2.1, (hsection p).2.2.1⟩, ?_⟩
  change Integrable J (Q.map P) ∧ Integrable K (Q.map P) ∧
    (∫ p, J p ∂Q.map P) = ∫ p, K p ∂Q.map P
  refine ⟨(integrable_map_measure hJm.aestronglyMeasurable hP.aemeasurable).2 ?_,
    (integrable_map_measure hKm.aestronglyMeasurable hP.aemeasurable).2 ?_, ?_⟩
  · rw [hJcomp]
    exact hleft
  · rw [hKcomp]
    exact hright.comp_measurable hO
  · rw [integral_map hP.aemeasurable hJm.aestronglyMeasurable,
      integral_map hP.aemeasurable hKm.aestronglyMeasurable]
    change integral Q (J ∘ P) = integral Q (K ∘ P)
    rw [hJcomp, hKcomp]
    change (∫ w, G (O w) * f (U w) ∂Q) = ∫ w, K₀ (O w) ∂Q
    rw [← integral_map hO.aemeasurable hright.aestronglyMeasurable]
    exact heq

end PathLaws.Polymer.OCY
