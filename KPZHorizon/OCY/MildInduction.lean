module

public import KPZHorizon.OCY.MildCalculus

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws Filter Set
open PathLaws.Polymer.SemiDiscrete
open PathLaws.StochasticIntegral DeterministicKernel
open scoped NNReal Topology

namespace KPZHorizon.MildInduction

/-- The difference equation at the end of H, Lemma Yrep has only the zero
solution: its integrating factor has derivative zero on the restart window. -/
theorem eq_zero_of_integral_neg {T : ℝ≥0} (a : Iic T)
    (X : Iic T → ℝ) (hX : ContinuousOn X (Icc a ⟨T, le_rfl⟩))
    (he : ∀ t, a ≤ t →
      Integrable X ((occupationTimeMeasure T).restrict (Ioc a t)) ∧
      X t = -(∫ v in Ioc a t, X v ∂occupationTimeMeasure T)) :
    ∀ t, a ≤ t → X t = 0 := by
  let b : Iic T := ⟨T, le_rfl⟩
  let α : ℝ := (a.1 : ℝ)
  let τ : ℝ → Iic T := fun r => ⟨min (max r.toNNReal a.1) T, min_le_right _ _⟩
  have hcτ : Continuous τ :=
    ((continuous_real_toNNReal.max continuous_const).min continuous_const).subtype_mk _
  have hτ (r : ℝ) : τ r ∈ Icc a b :=
    ⟨le_min (le_max_right _ _) a.2, (τ r).2⟩
  have hτv (v : Iic T) (hv : a ≤ v) : τ (v.1 : ℝ) = v := by
    apply Subtype.ext
    change min (max (v.1 : ℝ).toNNReal a.1) T = v.1
    rw [Real.toNNReal_coe, max_eq_left (show a.1 ≤ v.1 from hv), min_eq_left (show v.1 ≤ T from v.2)]
  have hτr (r : ℝ) (hr : r ∈ Icc α (T : ℝ)) : ((τ r).1 : ℝ) = r := by
    have hr0 : 0 ≤ r := a.1.2.trans hr.1
    have hl : a.1 ≤ r.toNNReal := by
      change α ≤ (r.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hr0]
      exact hr.1
    have hu : r.toNNReal ≤ T := by
      change (r.toNNReal : ℝ) ≤ (T : ℝ)
      rw [Real.coe_toNNReal _ hr0]
      exact hr.2
    change (↑(min (max r.toNNReal a.1) T) : ℝ) = r
    rw [max_eq_left hl, min_eq_left hu, Real.coe_toNNReal _ hr0]
  let g := X ∘ τ
  have hg : Continuous g := continuousOn_univ.mp (hX.comp hcτ.continuousOn (fun r _ => hτ r))
  have htime := occupationTimeMeasure_setIntegral_eq (T := T) g
    (hg.continuousOn.integrableOn_compact isCompact_Icc)
  have hgint (r : ℝ) (hr : r ∈ Icc α (T : ℝ)) :
      g r = -(∫ v in α..r, g v) := by
    have heq : (∫ v in Ioc a (τ r), g (v.1 : ℝ) ∂occupationTimeMeasure T) =
        ∫ v in Ioc a (τ r), X v ∂occupationTimeMeasure T :=
      setIntegral_congr_fun measurableSet_Ioc fun v hv =>
        congrArg X (hτv v hv.1.le)
    rw [intervalIntegral.integral_of_le hr.1]
    have hh := htime.2 a (τ r) (hτ r).1
    rw [hτr r hr, heq] at hh
    exact (he (τ r) (hτ r).1).2.trans (congrArg Neg.neg hh)
  have hd (r : ℝ) (hr : r ∈ Icc α (T : ℝ)) :
      HasDerivWithinAt g (-g r) (Icc α (T : ℝ)) r := by
    exact ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable α r)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).neg.hasDerivWithinAt).congr
        (fun s hs => hgint s hs) (hgint r hr)
  have hprod (r : ℝ) (hr : r ∈ Icc α (T : ℝ)) :
      HasDerivWithinAt (fun s => Real.exp s * g s) 0 (Icc α (T : ℝ)) r := by
    convert (Real.hasDerivAt_exp r).hasDerivWithinAt.mul (hd r hr) using 1
    ring
  intro t ht
  have heq := (convex_Icc α (T : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hprod (fun _ _ => le_of_eq (norm_zero : ‖(0 : ℝ)‖ = 0))
    ⟨le_rfl, a.2⟩ ⟨ht, t.2⟩
  have ha : g α = 0 := by rw [hgint α ⟨le_rfl, a.2⟩, intervalIntegral.integral_same, neg_zero]
  simp only [ha, mul_zero, sub_zero, zero_mul, norm_le_zero_iff] at heq
  have hg0 := (mul_eq_zero.mp heq).resolve_left (Real.exp_ne_zero _)
  exact (congrArg X (hτv t ht)).symm.trans hg0

end KPZHorizon.MildInduction

namespace KPZHorizon

/-- H, Lemma Yrep on a bounded forward window, with the restart time arbitrary
and one event for all terminal times. The stochastic Leibniz rule and the
integrating-factor differential give the same triangular system. -/
theorem ySd_restarted_mild_impl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (x : ℝ) (T : ℝ≥0) :
    ∃ hForward : IsBrownianVectorOn
        (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1))
        1 T (fun u ω => forwardBrownianVector (sdRows B mn) x u.1 ω) P,
    ∀ ε : Set.Iic T,
    ∃ (F : Set.Iic T → Set.Icc mn.1.1 mn.1.2 →
        elementaryIntegralDomain
          (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1)) T P)
      (J : Set.Icc mn.1.1 mn.1.2 → Set.Iic T → Ω → ℝ),
      (∀ t : Set.Iic T, ε ≤ t → ∀ j : Set.Icc mn.1.1 mn.1.2,
        (∀ᵐ z ∂timeProbabilityMeasure T P,
          (F t j).1 z = deterministicKernelInput
            (sdPoissonKernel mn.1.2 j.1) (ySdForward B γ mn j x) ε t z.1 z.2) ∧
        J j t =ᵐ[P] (brownianIntegralL2 hForward j t (F t j) : Ω → ℝ)) ∧
      ∀ᵐ ω ∂P,
        (∀ j : Set.Icc mn.1.1 mn.1.2,
          ContinuousOn (fun t => J j t ω) (Set.Icc ε ⟨T, le_rfl⟩)) ∧
        ∀ t : Set.Iic T, ε ≤ t →
          ySd (fun r => B r ω) γ mn
            ⟨(x, x + (t.1 : ℝ)), le_add_of_nonneg_right t.1.2⟩ =
          (∑ j : Set.Icc mn.1.1 mn.1.2,
            sdPoissonKernel mn.1.2 j.1 (t.1 : ℝ) (ε.1 : ℝ) *
              ySdForward B γ mn j x ε.1 ω) +
          γ.1 * ∑ j : Set.Icc mn.1.1 mn.1.2, J j t ω := by
  classical
  let Row := Icc mn.1.1 mn.1.2
  let b : Iic T := ⟨T, le_rfl⟩
  let H (j : Row) := ySdForward B γ mn j x
  let hF := MildAux.rows_brownian P B hBmeas hB hindep mn x T
  refine ⟨hF, fun a => ?_⟩
  obtain ⟨f, U, hf, hU, hY⟩ := MildAux.forward_differential P B hBmeas hB hindep γ mn x T
  have hcont (j : Row) (ω : Ω) : Continuous (fun t : Iic T => H j t.1 ω) := by
    simpa only [H, ySdForward, Function.comp_def] using
      (MildAux.continuous_forward (fun r => B r ω) γ mn j x).comp continuous_subtype_val
  have hHadapted (j : Row) : IsContinuousAdaptedOn
      (forwardBrownianFiltration (sdRows B mn) x (fun k => hBmeas k.1)) T P (H j) :=
    ⟨MildAux.adapted_forward P B hBmeas γ mn x T hF j, Eventually.of_forall (hcont j)⟩
  choose F J hfixed hJ using fun j : Row =>
    MildCalculus.poisson_convolution hF j j.1 a (H j) (hHadapted j) (f j) (U j) (hf j) (hU j)
  refine ⟨fun t j => F j mn.1.2 t, fun j t => J j mn.1.2 t,
    fun t ht j => hfixed j mn.1.2 t ht, ?_⟩
  filter_upwards [hY, ae_all_iff.mpr hJ] with ω hYω hJω
  refine ⟨fun j => (hJω j mn.1.2).1, ?_⟩
  -- Differentiate the deterministic restart sum and the sum of Brownian convolutions.
  let S (k : ℤ) (t : Iic T) := ∑ j : Row, sdPoissonKernel k j.1 (t.1 : ℝ) (a.1 : ℝ) * H j a.1 ω
  let V (k : ℤ) (t : Iic T) := ∑ j : Row, J j k t ω
  let M (k : ℤ) (t : Iic T) := S k t + γ.1 * V k t
  obtain ⟨hSc, hSa, hSbelow, hSdiff⟩ :=
    MildCalculus.poisson_restart_sum (m := mn.1.1) (n := mn.1.2) a (fun j => H j a.1 ω)
  have hMbelow (k : ℤ) (hk : k < mn.1.1) (t : Iic T) (ht : a ≤ t) : M k t = 0 := by
    have hv : V k t = 0 := Finset.sum_eq_zero fun j _ => (hJω j k).2.2.1 (hk.trans_le j.2.1) t ht
    change S k t + γ.1 * V k t = 0
    rw [show S k t = 0 from hSbelow k hk t, hv, mul_zero, add_zero]
  have hMc (k : ℤ) : ContinuousOn (M k) (Icc a b) :=
    (hSc k).add ((continuousOn_finsetSum _ fun j _ => (hJω j k).1).const_mul γ.1)
  have hVdiff (j : Row) (t : Iic T) (ht : a ≤ t) :
      Integrable (fun v => V (j.1 - 1) v - V j.1 v) ((occupationTimeMeasure T).restrict (Ioc a t)) ∧
      V j.1 t = U j t ω - U j a ω + ∫ v in Ioc a t, V (j.1 - 1) v - V j.1 v ∂occupationTimeMeasure T := by
    let d (i : Row) (v : Iic T) := J i (j.1 - 1) v ω - J i j.1 v ω
    have hi (i : Row) : Integrable (d i) ((occupationTimeMeasure T).restrict (Ioc a t)) :=
      ((hJω i j.1).2.2.2.1).mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc_right (show t ≤ b from t.2)) le_rfl)
    have hsum (v : Iic T) : (∑ i, d i v) = V (j.1 - 1) v - V j.1 v :=
      Finset.sum_sub_distrib _ _
    refine ⟨(integrable_finsetSum _ fun i _ => hi i).congr (Eventually.of_forall hsum), ?_⟩
    have he (i : Row) := (hJω i j.1).2.2.2.2 t ht
    have hdiag : (∑ i : Row, if j.1 = i.1 then U i t ω - U i a ω else 0) = U j t ω - U j a ω := by
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl]
      · intro i _ hi
        exact ite_eq_right (fun h => hi (Subtype.ext h.symm))
      · intro h
        exact (h (Finset.mem_univ j)).elim
    change (∑ i : Row, J i j.1 t ω) = _
    simp_rw [he]
    simp only [Finset.sum_add_distrib, hdiag]
    simp_rw [← hsum]
    rw [integral_finsetSum _ fun i _ => hi i]
  have hMdiff (j : Row) (t : Iic T) (ht : a ≤ t) :
      Integrable (fun v => M (j.1 - 1) v - M j.1 v) ((occupationTimeMeasure T).restrict (Ioc a t)) ∧
      M j.1 t - H j a.1 ω = γ.1 * (U j t ω - U j a ω) +
        ∫ v in Ioc a t, M (j.1 - 1) v - M j.1 v ∂occupationTimeMeasure T := by
    obtain ⟨hsi, hsd⟩ := hSdiff j.1 t ht
    obtain ⟨hvi, hvd⟩ := hVdiff j t ht
    have he (v : Iic T) : M (j.1 - 1) v - M j.1 v =
        (S (j.1 - 1) v - S j.1 v) + γ.1 * (V (j.1 - 1) v - V j.1 v) := by
      dsimp only [M]
      ring
    refine ⟨(hsi.add (hvi.const_mul _)).congr (Eventually.of_forall fun v => (he v).symm), ?_⟩
    simp_rw [he]
    rw [integral_add hsi (hvi.const_mul _), integral_const_mul]
    have hs : S j.1 t - S j.1 a =
        ∫ v in Ioc a t, S (j.1 - 1) v - S j.1 v ∂occupationTimeMeasure T := hsd
    change S j.1 t + γ.1 * V j.1 t - H j a.1 ω = _
    rw [← show S j.1 a = H j a.1 ω from hSa j, ← hs, hvd]
    ring
  -- Compare the two triangular systems in increasing order of the terminal level.
  have hind (d : ℕ) : ∀ j : Row, (j.1 - mn.1.1).toNat = d →
      ∀ t : Iic T, a ≤ t → H j t.1 ω = M j.1 t := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j hj
      let D (v : Iic T) := (if h : mn.1.1 < j.1 then
        H ⟨j.1 - 1, by have htop := j.2.2; constructor <;> omega⟩ v.1 ω
        else 0) - H j v.1 ω
      have hprev (v : Iic T) (hv : a ≤ v) :
          D v = M (j.1 - 1) v - H j v.1 ω := by
        dsimp only [D]
        by_cases h : mn.1.1 < j.1
        · let p : Row := ⟨j.1 - 1, by have htop := j.2.2; constructor <;> omega⟩
          have hd : (p.1 - mn.1.1).toNat < d := by
            change (j.1 - 1 - mn.1.1).toNat < d
            omega
          rw [dite_eq_left h]
          exact congrArg (· - H j v.1 ω) (ih _ hd p rfl v hv)
        · rw [dite_eq_right h, hMbelow _ (by omega) v hv]
      let X (v : Iic T) := H j v.1 ω - M j.1 v
      have hX : ContinuousOn X (Icc a b) := (hcont j ω).continuousOn.sub (hMc j.1)
      have hHeq (t : Iic T) (ht : a ≤ t) : H j t.1 ω - H j a.1 ω =
          γ.1 * (U j t ω - U j a ω) + ∫ v in Ioc a t, D v ∂occupationTimeMeasure T :=
        (hYω j).2 a t ht
      have hDi : Integrable D (occupationTimeMeasure T) := (hYω j).1
      have hXe (t : Iic T) (ht : a ≤ t) :
          X t = -(∫ v in Ioc a t, X v ∂occupationTimeMeasure T) := by
        obtain ⟨hMi, hMe⟩ := hMdiff j t ht
        calc
          X t = (∫ v in Ioc a t, D v ∂occupationTimeMeasure T) -
              ∫ v in Ioc a t, M (j.1 - 1) v - M j.1 v ∂occupationTimeMeasure T := by
            dsimp only [X]
            linarith only [hHeq t ht, hMe]
          _ = ∫ v in Ioc a t, -X v ∂occupationTimeMeasure T := by
            rw [← integral_sub hDi.integrableOn hMi]
            apply setIntegral_congr_fun measurableSet_Ioc
            intro v hv
            change D v - (M (j.1 - 1) v - M j.1 v) = -X v
            rw [hprev v hv.1.le]
            dsimp only [X]
            ring
          _ = _ := integral_neg _
      have hXi (t : Iic T) : Integrable X ((occupationTimeMeasure T).restrict (Ioc a t)) :=
        (hX.integrableOn_compact isCompact_Icc).mono_set (fun v hv => ⟨hv.1.le, hv.2.trans t.2⟩)
      exact fun t ht => sub_eq_zero.mp (MildInduction.eq_zero_of_integral_neg a X hX
        (fun v hv => ⟨hXi v, hXe v hv⟩) t ht)
  intro t ht
  let j : Row := ⟨mn.1.2, ⟨mn.2, le_rfl⟩⟩
  have hh := hind (j.1 - mn.1.1).toNat j rfl t ht
  exact hh

/-- The expectation in H, Ygamexp follows by restarting at zero, using
the initial delta and the zero mean of the Brownian integrals. -/
theorem integral_ySd_impl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints) :
    Integrable (fun ω => ySd (fun r => B r ω) γ mn xy) P ∧
    (∫ ω, ySd (fun r => B r ω) γ mn xy ∂P) =
      PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) := by
  classical
  let L := xy.1.2 - xy.1.1
  let T : ℝ≥0 := ⟨L, sub_nonneg.mpr xy.2⟩
  let a : Iic T := ⟨0, T.2⟩
  let t : Iic T := ⟨T, le_rfl⟩
  let Row := Icc mn.1.1 mn.1.2
  let j₀ : Row := ⟨mn.1.1, ⟨le_rfl, mn.2⟩⟩
  let y := fun ω => ySd (fun r => B r ω) γ mn xy
  let q := PathLaws.Poisson.q (mn.1.2 - mn.1.1) L
  have hay : a ≤ t := T.2
  have hy : Integrable y P :=
    (ySd_l2_bound_impl P B hBmeas hB hindep γ mn xy).1.integrable (by norm_num)
  obtain ⟨hF, hrep⟩ := ySd_restarted_mild_impl P B hBmeas hB hindep γ mn xy.1.1 T
  obtain ⟨F, J, hfixed, he⟩ := hrep a
  have hInit (j : Row) (ω : Ω) :
      ySdForward B γ mn j xy.1.1 a.1 ω = if j.1 = mn.1.1 then 1 else 0 := by
    have hxy0 : (⟨(xy.1.1, xy.1.1 + (a.1 : ℝ)), le_add_of_nonneg_right a.1.2⟩ :
        OrderedEndpoints) = ⟨(xy.1.1, xy.1.1), le_rfl⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl (add_zero _)
    calc
      _ = ySd (fun r => B r ω) γ ⟨(mn.1.1, j.1), j.2.1⟩ ⟨(xy.1.1, xy.1.1), le_rfl⟩ :=
        congrArg (fun e => ySd (fun r => B r ω) γ ⟨(mn.1.1, j.1), j.2.1⟩ e) hxy0
      _ = _ := ySd_initial_impl _ _ _ _
  have hsum (ω : Ω) :
      (∑ j : Row, sdPoissonKernel mn.1.2 j.1 (t.1 : ℝ) (a.1 : ℝ) *
        ySdForward B γ mn j xy.1.1 a.1 ω) = q := by
    rw [Finset.sum_eq_single j₀]
    · have hj : j₀.1 = mn.1.1 := rfl
      rw [hInit, ite_eq_left hj, mul_one]
      change PathLaws.Poisson.q (mn.1.2 - mn.1.1) (L - 0) = q
      rw [sub_zero]
    · intro i _ hi
      rw [hInit, ite_eq_right (fun h => hi (Subtype.ext h)), mul_zero]
    · intro h
      exact (h (Finset.mem_univ j₀)).elim
  have hxy : (⟨(xy.1.1, xy.1.1 + (t.1 : ℝ)), le_add_of_nonneg_right t.1.2⟩ :
      OrderedEndpoints) = xy := by
    apply Subtype.ext
    exact Prod.ext rfl (show xy.1.1 + (xy.1.2 - xy.1.1) = xy.1.2 by ring)
  have hyrep : y =ᵐ[P] fun ω => q + γ.1 * ∑ j : Row, J j t ω := by
    filter_upwards [he] with ω hw
    have hh := hw.2 t hay
    change ySd (fun r => B r ω) γ mn
      ⟨(xy.1.1, xy.1.1 + (t.1 : ℝ)), le_add_of_nonneg_right t.1.2⟩ =
        (∑ j : Row, sdPoissonKernel mn.1.2 j.1 (t.1 : ℝ) (a.1 : ℝ) *
          ySdForward B γ mn j xy.1.1 a.1 ω) + γ.1 * ∑ j : Row, J j t ω at hh
    rw [hsum] at hh
    exact (congrArg (ySd (fun r => B r ω) γ mn) hxy).symm.trans hh
  -- Every term in the finite stochastic sum is integrable and centered.
  have hmean (j : Row) : Integrable (J j t) P ∧ (∫ ω, J j t ω ∂P) = 0 := by
    have hm := integral_brownianIntegralL2_provider hF j t (F t j)
    have hr := (hfixed t hay j).2
    exact ⟨hm.1.congr hr.symm, (integral_congr_ae hr).trans hm.2⟩
  refine ⟨hy, (integral_congr_ae hyrep).trans ?_⟩
  have hi : Integrable (fun ω => ∑ j : Row, J j t ω) P :=
    integrable_finsetSum _ fun j _ => (hmean j).1
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_finsetSum _ (fun j _ => (hmean j).1)]
  simp only [(hmean _).2, Finset.sum_const_zero, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul]
  rfl

end KPZHorizon

end
