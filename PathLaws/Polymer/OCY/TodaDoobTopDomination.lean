module

public import PathLaws.Polymer.OCY.TodaDoobInteriorTopBridge
public import PathLaws.BrownianBridgeGibbs.Association

/-! Top-curve domination for the finite-start Toda Doob law, from
Corwin–Hammond, `RNFKeqnSpec`, and the corrected wall ordering. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

private instance exterior_locallyCompact (t a b : ℝ≥0) :
    LocallyCompactSpace ↥((Iic a ∪ Ici b) ∩ Iic t) :=
  ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace

private theorem integrable_bounded {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] {f : S → ℝ} (hf : Measurable f)
    (hb : ∃ c : ℝ, ∀ p, |f p| ≤ c) : Integrable f ν := by
  obtain ⟨c, hc⟩ := hb
  exact (integrable_const c).mono' hf.aestronglyMeasurable
    (ae_of_all ν fun p => (Real.norm_eq_abs (f p)).symm ▸ hc p)

-- Harris followed by division by the actual positive normalizer.
private theorem normalized_bridge_order {s t : ℝ} (h : s < t) (y x : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (ρ : C(Icc s t, ℝ) → ℝ) (hρm : Measurable ρ)
    (hρp : ∀ p, 0 < ρ p) (hρb : ∀ p, ρ p ≤ 1) (hρmono : Monotone ρ)
    (ν : Measure C(Icc s t, ℝ)) [IsProbabilityMeasure ν]
    (hZ : 0 < ∫ p, ρ p ∂brownianBridgeLaw h y x W)
    (hν : ν = (ENNReal.ofReal (∫ p, ρ p ∂brownianBridgeLaw h y x W))⁻¹ •
      (brownianBridgeLaw h y x W : Measure C(Icc s t, ℝ)).withDensity
        (fun p => ENNReal.ofReal (ρ p)))
    (f : C(Icc s t, ℝ) → ℝ) (hf : Measurable f)
    (hfb : ∃ c : ℝ, ∀ p, |f p| ≤ c) (hfm : Monotone f) :
    Integrable ρ (brownianBridgeLaw h y x W : Measure C(Icc s t, ℝ)) ∧
      Integrable f (brownianBridgeLaw h y x W : Measure C(Icc s t, ℝ)) ∧ Integrable f ν ∧
      (∫ p, f p ∂brownianBridgeLaw h y x W) ≤ ∫ p, f p ∂ν := by
  let F := (brownianBridgeLaw h y x W : Measure C(Icc s t, ℝ))
  let Z := ∫ p, ρ p ∂F
  change 0 < Z at hZ
  change ν = (ENNReal.ofReal Z)⁻¹ • F.withDensity (fun p => ENNReal.ofReal (ρ p)) at hν
  have hassoc := PathLaws.integral_mul_ge_mul_integral_brownianBridgeLaw
    h y x W hW ρ f hρm hf (fun p q hpq => hρmono hpq) (fun p q hpq => hfm hpq)
    ⟨1, fun p => (abs_of_pos (hρp p)).trans_le (hρb p)⟩ hfb
  have hint : (∫ p, f p ∂ν) = Z⁻¹ * ∫ p, ρ p * f p ∂F := by
    rw [hν, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul]
    apply congrArg (fun z : ℝ => Z⁻¹ * z)
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change (ENNReal.ofReal (ρ p)).toReal * f p = ρ p * f p
      rw [ENNReal.toReal_ofReal (hρp p).le]
  refine ⟨hassoc.1, hassoc.2.1, integrable_bounded ν hf hfb, ?_⟩
  calc
    (∫ p, f p ∂F) ≤ (∫ p, ρ p * f p ∂F) / Z :=
      (le_div_iff₀ hZ).mpr (by simpa only [mul_comm] using hassoc.2.2.2)
    _ = ∫ p, f p ∂ν := by rw [hint, div_eq_inv_mul]

-- Disintegration of a deterministic observation is supported on its actual fibers.
private theorem observation_fibers {S A T : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace T]
    (Q : Measure S) [IsFiniteMeasure Q] (O : S → A) (r : A → T)
    (hO : Measurable O) (hr : Measurable r)
    (D : Kernel T A) [IsMarkovKernel D]
    (hD : Q.map (fun w => (r (O w), O w)) = (Q.map (r ∘ O)) ⊗ₘ D)
    (hs : MeasurableSet {p : T × A | r p.2 ≠ p.1}) :
    ∀ᵐ e ∂Q.map (r ∘ O), ∀ᵐ o ∂D e, r o = e := by
  have hzero : ((Q.map (r ∘ O)) ⊗ₘ D) {p : T × A | r p.2 ≠ p.1} = 0 := by
    rw [← hD, Measure.map_apply
      (show Measurable (fun w => (r (O w), O w)) from (hr.comp hO).prodMk hO) hs]
    simp only [Set.preimage_ofPred_eq, ne_eq, not_true_eq_false, ofPred_false, measure_empty]
  rw [Measure.compProd_apply hs,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)] at hzero
  filter_upwards [hzero] with e he
  exact ae_iff.mpr he

-- The original joint laws identify the mixture kernel after coarsening.
private theorem mixture_joint {S A T E : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace T] [MeasurableSpace E]
    (Q : Measure S) [IsFiniteMeasure Q] (O : S → A) (r : A → T) (U : S → E)
    (hO : Measurable O) (hr : Measurable r) (hU : Measurable U)
    (C : Kernel A E) [IsMarkovKernel C] (D : Kernel T A) [IsMarkovKernel D]
    (hC : Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C)
    (hD : Q.map (fun w => (r (O w), O w)) = (Q.map (r ∘ O)) ⊗ₘ D) :
    Q.map (fun w => (r (O w), U w)) = (Q.map (r ∘ O)) ⊗ₘ (C ∘ₖ D) := by
  have hmap : Q.map (fun w => (r (O w), U w)) =
      (Q.map (fun w => (O w, U w))).map (fun p => (r p.1, p.2)) := by
    rw [Measure.map_map (by fun_prop) (hO.prodMk hU)]
    rfl
  rw [hmap, hC]
  apply Measure.ext_of_lintegral
  intro g hg
  let L : Kernel (T × A) E := C.comap Prod.snd measurable_snd
  have hm : Measurable (fun q : T × A => ∫⁻ p, g (q.1, p) ∂C q.2) :=
    (show Measurable (fun v : (T × A) × E => g (v.1.1, v.2)) by
      fun_prop).lintegral_kernel_prod_right' (κ := L)
  have hchange := congrArg (fun ν : Measure (T × A) =>
    ∫⁻ q, ∫⁻ p, g (q.1, p) ∂C q.2 ∂ν) hD
  rw [lintegral_map hm
    (show Measurable (fun w => (r (O w), O w)) from (hr.comp hO).prodMk hO),
    Measure.lintegral_compProd hm] at hchange
  rw [lintegral_map hg (by fun_prop), Measure.lintegral_compProd (by fun_prop),
    Measure.lintegral_compProd hg]
  have hleft := lintegral_map (μ := Q)
    (show Measurable (fun o => ∫⁻ p, g (r o, p) ∂C o) from
      hm.comp (hr.prodMk measurable_id)) hO
  calc
    _ = ∫⁻ e, ∫⁻ o, ∫⁻ p, g (e, p) ∂C o ∂D e ∂Q.map (r ∘ O) :=
      hleft.trans hchange
    _ = _ := lintegral_congr fun e =>
      (Kernel.lintegral_comp C D e (hg.comp measurable_prodMk_left)).symm

-- Fix the conull fiber and kernel equalities before averaging any real test.
private theorem conditional_orders {S A T E : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace T] [MeasurableEq T]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [Preorder E]
    (Q : Measure S) [IsProbabilityMeasure Q]
    (O : S → A) (r : A → T) (U : S → E)
    (hO : Measurable O) (hr : Measurable r) (hU : Measurable U)
    (C : Kernel A E) [IsMarkovKernel C] (F : T → Measure E)
    (hF : ∀ e, IsProbabilityMeasure (F e))
    (hJ : Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C)
    (hcond : condDistrib U O Q =ᵐ[Q.map O] C)
    (horder : ∀ o f, Measurable f → (∃ c : ℝ, ∀ p, |f p| ≤ c) → Monotone f →
      Integrable f (F (r o)) ∧ Integrable f (C o) ∧
        (∫ p, f p ∂F (r o)) ≤ ∫ p, f p ∂C o) :
    (∀ᵐ o ∂Q.map O,
      ∀ f : E → ℝ, Measurable f → (∃ c : ℝ, ∀ p, |f p| ≤ c) → Monotone f →
        Integrable f (F (r o)) ∧ Integrable f (condDistrib U O Q o) ∧
          (∫ p, f p ∂F (r o)) ≤ ∫ p, f p ∂condDistrib U O Q o) ∧
    (∀ᵐ e ∂Q.map (r ∘ O),
      ∀ f : E → ℝ, Measurable f → (∃ c : ℝ, ∀ p, |f p| ≤ c) → Monotone f →
        Integrable f (F e) ∧ Integrable f (condDistrib U (r ∘ O) Q e) ∧
          (∫ p, f p ∂F e) ≤ ∫ p, f p ∂condDistrib U (r ∘ O) Q e) := by
  constructor
  · filter_upwards [hcond] with o ho
    intro f hf hfb hfm
    rw [ho]
    exact horder o f hf hfb hfm
  · let μ := Q.map (r ∘ O)
    let D := condDistrib O (r ∘ O) Q
    -- The observation joint law gives zero mass to mismatched fibers.
    have hD : Q.map (fun w => (r (O w), O w)) = μ ⊗ₘ D :=
      (compProd_map_condDistrib (hr.comp hO).aemeasurable hO.aemeasurable).symm
    have hdiag : MeasurableSet {p : T × A | r p.2 ≠ p.1} :=
      (measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst).compl
    have hfib : ∀ᵐ e ∂μ, ∀ᵐ o ∂D e, r o = e :=
      observation_fibers Q O r hO hr D hD hdiag
    -- The two native joint laws identify the composed conditional kernel.
    let Ctop := C ∘ₖ D
    have hJtop : Q.map (fun w => (r (O w), U w)) = μ ⊗ₘ Ctop :=
      mixture_joint Q O r U hO hr hU C D hJ hD
    have htop := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (hr.comp hO) hU hJtop
    filter_upwards [hfib, htop] with e he hce
    intro f hf hfb hfm
    have := hF e
    have hfi := integrable_bounded (F e) hf hfb
    have hci : Integrable f ((C ∘ₖ D) e) := integrable_bounded _ hf hfb
    rw [hce]
    refine ⟨hfi, hci, ?_⟩
    have hle : ∀ᵐ o ∂D e, (∫ p, f p ∂F e) ≤ ∫ p, f p ∂C o := by
      filter_upwards [he] with o ho
      have hh := (horder o f hf hfb hfm).2.2
      rwa [ho] at hh
    have havg := integral_mono_ae (integrable_const (∫ p, f p ∂F e))
      hci.integral_comp hle
    rw [Kernel.integral_comp hci]
    simpa only [integral_const, probReal_univ, one_smul] using havg

/-- Corwin–Hammond, RNFKeqnSpec and the corrected wall ordering:
under the actual fixed-start Toda Doob measure, the top segment dominates its
endpoint-matched free bridge for every bounded measurable increasing test.
Both full-exterior and top-exterior conditioning have one common conull set
before the test is chosen. The accepted bridge and density certificates are
retained, including endpoint windows and the empty bond at rank zero. -/
theorem exists_smooth_whittaker_doob_interior_top_domination (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittaker_value N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
          Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t) / ψ x
        (∀ (x : TodaState N) (t : ℝ≥0),
          (∀ w : InputPaths N,
            Integrable (fun u : Iic t => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ u.1) -
                (x i.castSucc + w i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ w, 0 < R t x w) ∧ Integrable (R t x) (brownianInputLaw N W) ∧
          (∫ w, R t x w ∂brownianInputLaw N W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
          is_conservative_transition_semigroup N K ∧
          (∀ t x, K t x = Measure.map (fun w : InputPaths N => fun i => x i + w i t)
            ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w)))) ∧
          ∀ (x : TodaState N) (t a b : ℝ≥0) (hab : a < b) (hbt : b ≤ t),
            let E := C(Icc (a : ℝ) (b : ℝ), ℝ)
            let τ := volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)
            let A := C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) × (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ))
            let H := (ℝ × ℝ) × ({i : Fin N // i.1 = 0} → E)
            let O : InputPaths N → A := fun w =>
              (⟨fun v => x 0 + w 0 v.1, by fun_prop⟩,
                fun i => brownianSegment t (x i.succ) (w i.succ))
            let U : InputPaths N → E := fun w =>
              ⟨fun s => x 0 + w 0 ⟨s.1, a.coe_nonneg.trans s.2.1⟩, by fun_prop⟩
            let M : A → H := fun o =>
              ((o.1 ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩, o.1 ⟨b, Or.inr le_rfl, hbt⟩),
                fun i => ⟨fun s => o.2 i.1 ⟨s.1, a.coe_nonneg.trans s.2.1,
                  s.2.2.trans (show (b : ℝ) ≤ t from hbt)⟩,
                    (o.2 i.1).continuous.comp (by fun_prop)⟩)
            let Y := fun w : InputPaths N => fun i => x i + w i t
            let P := brownianInputLaw N W
            let Q := P.withDensity (fun w => ENNReal.ofReal (R t x w))
            let V₀ := fun (d : H) (z : E) (s : Icc (a : ℝ) (b : ℝ)) =>
              ∑ i : {i : Fin N // i.1 = 0}, Real.exp (d.2 i s - z s)
            let ρ₀ := fun d z => Real.exp (-(∫ s, V₀ d z s ∂τ))
            let F := fun d : H => (brownianBridgeLaw (show (a : ℝ) < b from hab)
              d.1.1 d.1.2 W : Measure E)
            let Z₀ := fun d => ∫ z, ρ₀ d z ∂F d
            let Otop := Prod.fst ∘ O
            let Ftop := fun e : C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) =>
              (brownianBridgeLaw (show (a : ℝ) < b from hab)
                (e ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩)
                (e ⟨b, Or.inr le_rfl, hbt⟩) W : Measure E)
            (∀ d z, Integrable (V₀ d z) τ) ∧ Measurable (Function.uncurry ρ₀) ∧
              (∀ d z, 0 < ρ₀ d z ∧ ρ₀ d z ≤ 1) ∧
              ∃ hQ : IsProbabilityMeasure Q, letI := hQ
                ∃ B : Kernel H E, IsMarkovKernel B ∧
                  (∀ d, Integrable (ρ₀ d) (F d) ∧ 0 < Z₀ d ∧
                    B d = (ENNReal.ofReal (Z₀ d))⁻¹ •
                      (F d).withDensity (fun z => ENNReal.ofReal (ρ₀ d z))) ∧
                  ∃ C : Kernel A E, IsMarkovKernel C ∧ (∀ o, C o = B (M o)) ∧
                    Q.map Y = K t x ∧
                    Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C ∧
                    Q.map (fun w => (M (O w), U w)) = (Q.map (M ∘ O)) ⊗ₘ B ∧
                    condDistrib U O Q =ᵐ[Q.map O] C ∧
                    condDistrib U (M ∘ O) Q =ᵐ[Q.map (M ∘ O)] B ∧
                    (∀ᵐ o ∂Q.map O,
                      ∀ f : E → ℝ, Measurable f → (∃ c : ℝ, ∀ p, |f p| ≤ c) → Monotone f →
                        Integrable f (Ftop o.1) ∧ Integrable f (condDistrib U O Q o) ∧
                          (∫ p, f p ∂Ftop o.1) ≤ ∫ p, f p ∂condDistrib U O Q o) ∧
                    (∀ᵐ e ∂Q.map Otop,
                      ∀ f : E → ℝ, Measurable f → (∃ c : ℝ, ∀ p, |f p| ≤ c) → Monotone f →
                        Integrable f (Ftop e) ∧ Integrable f (condDistrib U Otop Q e) ∧
                          (∫ p, f p ∂Ftop e) ≤ ∫ p, f p ∂condDistrib U Otop Q e) := by
  classical
  obtain ⟨ψ, hs, hψ, hinterior⟩ := exists_smooth_whittaker_doob_interior_top_bridge N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, hlocal⟩ := hinterior W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro x t a b hab hbt E τ A H O U M Y P Q V₀ ρ₀ F Z₀ Otop Ftop
  obtain ⟨hi, hm, hb, hQ, B, hB, hBa, C, hC, hCM, hY, hJ, hMJ, hcond, hmin⟩ :=
    hlocal x t a b hab hbt
  change (∀ d z, Integrable (V₀ d z) τ) at hi
  change Measurable (Function.uncurry ρ₀) at hm
  change (∀ d z, 0 < ρ₀ d z ∧ ρ₀ d z ≤ 1) at hb
  change IsProbabilityMeasure Q at hQ
  change (∀ d, Integrable (ρ₀ d) (F d) ∧ 0 < Z₀ d ∧
    B d = (ENNReal.ofReal (Z₀ d))⁻¹ •
      (F d).withDensity (fun p => ENNReal.ofReal (ρ₀ d p))) at hBa
  change (∀ o, C o = B (M o)) at hCM
  change Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C at hJ
  change condDistrib U O Q =ᵐ[Q.map O] C at hcond
  have := hQ
  have := hB
  have := hC
  clear hinterior hlocal hcert hK hsem
  -- Increasing the top path decreases every bond, hence increases its weight.
  have hρmono (d : H) : Monotone (ρ₀ d) := by
    intro p q hpq
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply integral_mono (hi d q) (hi d p)
    intro s
    exact Finset.sum_le_sum fun i _ =>
      Real.exp_le_exp.mpr (sub_le_sub_left (hpq s) (d.2 i s))
  have hρm (d : H) : Measurable (ρ₀ d) :=
    hm.comp (measurable_const.prodMk measurable_id)
  -- Harris compares every bounded increasing test in each normalized section.
  have horder_data (d : H) (f : E → ℝ) (hf : Measurable f)
      (hfb : ∃ c : ℝ, ∀ p, |f p| ≤ c) (hfm : Monotone f) :
      Integrable f (F d) ∧ Integrable f (B d) ∧
        (∫ p, f p ∂F d) ≤ ∫ p, f p ∂B d := by
    exact (normalized_bridge_order (show (a : ℝ) < b from hab) d.1.1 d.1.2 W hW
      (ρ₀ d) (hρm d) (fun p => (hb d p).1) (fun p => (hb d p).2) (hρmono d)
      (B d) (hBa d).2.1 (hBa d).2.2 f hf hfb hfm).2
  have horder (o : A) (f : E → ℝ) (hf : Measurable f)
      (hfb : ∃ c : ℝ, ∀ p, |f p| ≤ c) (hfm : Monotone f) :
      Integrable f (Ftop o.1) ∧ Integrable f (C o) ∧
        (∫ p, f p ∂Ftop o.1) ≤ ∫ p, f p ∂C o := by
    rw [hCM o]
    exact horder_data (M o) f hf hfb hfm
  have hO : Measurable O := by
    apply Measurable.prodMk
    · apply ContinuousMap.measurable_iff_eval.mpr
      intro v
      exact measurable_const.add ((ContinuousMap.measurable_eval v.1).comp
        (measurable_pi_apply 0))
    · apply Measurable.of_eval
      intro i
      apply ContinuousMap.measurable_iff_eval.mpr
      intro s
      exact measurable_const.add ((ContinuousMap.measurable_eval
        (⟨s.1, s.2.1⟩ : ℝ≥0)).comp (measurable_pi_apply i.succ))
  have hU : Measurable U := ContinuousMap.measurable_iff_eval.mpr fun s =>
    measurable_const.add ((ContinuousMap.measurable_eval
      (⟨s.1, a.coe_nonneg.trans s.2.1⟩ : ℝ≥0)).comp (measurable_pi_apply 0))
  refine ⟨hi, hm, hb, hQ, B, hB, hBa, C, hC, hCM, hY, hJ, hMJ, hcond, hmin, ?_⟩
  exact conditional_orders Q O Prod.fst U hO measurable_fst hU C Ftop
    (fun _ => by dsimp only [Ftop]; infer_instance) hJ hcond horder

end PathLaws.Polymer.OCY
