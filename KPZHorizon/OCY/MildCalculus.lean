module

public import KPZHorizon.OCY.Mild
public import KPZHorizon.Frozen.OCY.Mild.SdPoissonKernel
public import PathLaws.StochasticIntegral.KernelDifferentiation

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws Filter Set
open PathLaws.StochasticIntegral DeterministicKernel
open scoped NNReal Topology

namespace KPZHorizon.MildCalculus

/-- The zero-extended Poisson kernel vanishes below the starting row (H, qdif). -/
theorem poisson_of_lt {n j : ℤ} (h : n < j) (t s : ℝ) : sdPoissonKernel n j t s = 0 := by
  rw [sdPoissonKernel, PathLaws.Poisson.q, dite_eq_right]
  exact fun ht => (not_le_of_gt (sub_neg.mpr h)) ht.1

/-- On the time diagonal only the equal-level Poisson coefficient survives (H, Ytildeeq). -/
theorem poisson_diag (n j : ℤ) (s : ℝ) :
    sdPoissonKernel n j s s = if n = j then 1 else 0 := by
  rcases lt_trichotomy n j with h | rfl | h
  · rw [poisson_of_lt h, ite_eq_right h.ne]
  · simp only [sdPoissonKernel, sub_self, PathLaws.Poisson.q_zero_zero_impl, ite_true]
  · rw [sdPoissonKernel, sub_self, PathLaws.Poisson.q_formula _ _ (sub_nonneg.mpr h.le) le_rfl,
      zero_pow (by omega : (n - j).toNat ≠ 0), mul_zero, zero_div, ite_eq_right h.ne']

private theorem poisson_formula_on (n j : ℤ) (t s : ℝ) (hst : s ≤ t) :
    sdPoissonKernel n j t s = if j ≤ n then
      Real.exp (-(t - s)) * (t - s) ^ (n - j).toNat / ((n - j).toNat.factorial : ℝ)
      else 0 := by
  by_cases h : j ≤ n
  · rw [ite_eq_left h]
    exact PathLaws.Poisson.q_formula _ _ (sub_nonneg.mpr h) (sub_nonneg.mpr hst)
  · rw [ite_eq_right h, poisson_of_lt (lt_of_not_ge h)]

private theorem poisson_continuousOn (n j : ℤ) (a b : ℝ≥0) :
    ContinuousOn (Function.uncurry (sdPoissonKernel n j)) (deterministicKernelTriangle a b) := by
  apply ContinuousOn.congr (f := fun p : ℝ × ℝ => if j ≤ n then
    Real.exp (-(p.1 - p.2)) * (p.1 - p.2) ^ (n - j).toNat /
      ((n - j).toNat.factorial : ℝ) else 0)
  · apply Continuous.continuousOn
    split_ifs <;> fun_prop
  · intro p hp
    exact poisson_formula_on n j p.1 p.2 hp.2.1

/-- The Poisson kernel has the one-sided derivative of H, qdif, including at the diagonal. -/
theorem poisson_c1 (n j : ℤ) (a b : ℝ≥0) :
    is_c1_deterministic_kernel_on (sdPoissonKernel n j)
      (fun t s => sdPoissonKernel (n - 1) j t s - sdPoissonKernel n j t s) a b := by
  refine ⟨poisson_continuousOn n j a b, (poisson_continuousOn (n - 1) j a b).sub
    (poisson_continuousOn n j a b), ?_⟩
  intro s _ t ht
  change HasDerivWithinAt (fun r => sdPoissonKernel n j r s)
    (sdPoissonKernel (n - 1) j t s - sdPoissonKernel n j t s) (Icc s (b : ℝ)) t
  rcases lt_trichotomy n j with h | rfl | h
  · rw [poisson_of_lt h, poisson_of_lt (by omega : n - 1 < j), sub_self]
    exact (hasDerivWithinAt_const t (Icc s (b : ℝ)) (0 : ℝ)).congr
      (fun r _ => poisson_of_lt h r s) (poisson_of_lt h t s)
  · have hK (r : ℝ) (hr : s ≤ r) : sdPoissonKernel n n r s = Real.exp (-(r - s)) := by
      rw [poisson_formula_on _ _ _ _ hr]
      simp
    rw [poisson_of_lt (by omega : n - 1 < n), hK t ht.1, zero_sub]
    have hd := (((hasDerivAt_id t).sub_const s).neg.exp).hasDerivWithinAt
      (s := Icc s (b : ℝ))
    change HasDerivWithinAt (fun r : ℝ => Real.exp (-(r - s)))
      (Real.exp (-(t - s)) * (-1)) (Icc s (b : ℝ)) t at hd
    exact (by simpa only [mul_neg, mul_one] using hd :
      HasDerivWithinAt (fun r : ℝ => Real.exp (-(r - s))) (-Real.exp (-(t - s)))
        (Icc s (b : ℝ)) t).congr (fun r hr => hK r hr.1) (hK t ht.1)
  · let k := (n - 1 - j).toNat
    have hk : (n - j).toNat = k + 1 := by dsimp only [k]; omega
    have hK (r : ℝ) (hr : s ≤ r) :
        sdPoissonKernel n j r s = Real.exp (-(r - s)) * (r - s) ^ (k + 1) /
          ((k + 1).factorial : ℝ) := by
      rw [poisson_formula_on _ _ _ _ hr, ite_eq_left h.le, hk]
    have hprev : sdPoissonKernel (n - 1) j t s =
        Real.exp (-(t - s)) * (t - s) ^ k / (k.factorial : ℝ) := by
      rw [poisson_formula_on _ _ _ _ ht.1, ite_eq_left (by omega : j ≤ n - 1)]
    have hd := ((hasDerivAt_id t).sub_const s)
    have he := ((hd.neg.exp).mul (hd.pow (k + 1))).div_const ((k + 1).factorial : ℝ)
    apply (he.hasDerivWithinAt.congr (fun r hr => hK r hr.1) (hK t ht.1)).congr_deriv
    change (Real.exp (-(t - s)) * (-1) * (t - s) ^ (k + 1) +
      Real.exp (-(t - s)) * (↑(k + 1) * (t - s) ^ (k + 1 - 1) * 1)) /
        ((k + 1).factorial : ℝ) = _
    rw [hprev, hK t ht.1]
    simp only [mul_one, Nat.add_sub_cancel, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (0 : ℝ) < k.factorial := by positivity
    have hk' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp [hfac.ne', hk'.ne']
    ring

section Integrals

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
variable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
variable {W : Iic T → Ω → EuclideanSpace ℝ ι}

private theorem window_predictable (a : Iic T) (H : ℝ≥0 → Ω → ℝ)
    (hH : AEStronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω => H z.1 z.2)
      (timeProbabilityMeasure T P))
    (f : elementaryIntegralDomain ℱ T P)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, (f.1 z) = H z.1 z.2) :
    ∃ H' : ℝ≥0 → Ω → ℝ,
      (∀ᵐ z ∂timeProbabilityMeasure T P, H' z.1 z.2 = H z.1 z.2) ∧
      IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H' a ⟨T, le_rfl⟩) ∧
      predictable_l2_on H' P a ⟨T, le_rfl⟩ := by
  let H' (u : ℝ≥0) (ω : Ω) := hH.mk (fun z : ℝ≥0 × Ω => H z.1 z.2) (u, ω)
  let S := Ioc a.1 T ×ˢ (univ : Set Ω)
  have hs : MeasurableSet[ℱ.predictable] S :=
    measurableSet_predictable_Ioc_prod a.1 T MeasurableSet.univ
  have hmask : Function.uncurry (deterministicKernelInput (fun _ _ => 1) H' a ⟨T, le_rfl⟩) =
      S.indicator (fun z : ℝ≥0 × Ω => H' z.1 z.2) := by
    funext z
    simp only [Function.uncurry, deterministicKernelInput, S, indicator_apply, mem_prod,
      mem_univ, and_true, mem_Ioc, one_mul]
  have hp : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H' a ⟨T, le_rfl⟩) := by
    unfold IsStronglyPredictable
    rw [hmask]
    exact hH.stronglyMeasurable_mk.indicator hs
  have he : (fun z : ℝ≥0 × Ω => H' z.1 z.2) =ᵐ[timeProbabilityMeasure T P]
      (fun z => H z.1 z.2) := hH.ae_eq_mk.symm
  refine ⟨H', he, hp, ?_⟩
  change MemLp (Function.uncurry (deterministicKernelInput (fun _ _ => 1) H' a ⟨T, le_rfl⟩))
    2 (timeProbabilityMeasure T P)
  rw [hmask]
  exact ((Lp.memLp f.1).ae_eq (EventuallyEq.trans hf he.symm)).indicator (predictable_le_product ℱ _ hs)

private theorem eq_zero_input (g : elementaryIntegralDomain ℱ T P)
    (hg : ∀ᵐ z ∂timeProbabilityMeasure T P, g.1 z = 0) : g = 0 := by
  apply Subtype.ext (Lp.ext _)
  exact EventuallyEq.trans hg (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := timeProbabilityMeasure T P)).symm

private theorem eq_ae_prod_of_sections {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ] [SFinite P] {f g : S × Ω → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod P)) (hg : AEStronglyMeasurable g (μ.prod P))
    (he : ∀ᵐ t ∂μ, (fun ω => f (t, ω)) =ᵐ[P] fun ω => g (t, ω)) :
    f =ᵐ[μ.prod P] g := by
  refine hf.ae_eq_mk.trans (EventuallyEq.trans ?_ hg.ae_eq_mk.symm)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable)).mpr
  filter_upwards [he, Measure.ae_ae_eq_curry_of_prod hf.ae_eq_mk,
    Measure.ae_ae_eq_curry_of_prod hg.ae_eq_mk] with t ht hft hgt
  exact hft.symm.trans (ht.trans hgt)

private theorem aestronglyMeasurable_cumulative {a b : Iic T} [SFinite P]
    {R : Iic T → Ω → ℝ}
    (hR : AEStronglyMeasurable (Function.uncurry R)
      (((occupationTimeMeasure T).restrict (Ioc a b)).prod P)) :
    AEStronglyMeasurable (fun p : Iic T × Ω =>
      ∫ v in Ioc a p.1, R v p.2 ∂occupationTimeMeasure T)
      (((occupationTimeMeasure T).restrict (Ioc a b)).prod P) := by
  let μ := (occupationTimeMeasure T).restrict (Ioc a b)
  let r := hR.mk (Function.uncurry R)
  have hr : StronglyMeasurable r := hR.stronglyMeasurable_mk
  let S : Set ((Iic T × Ω) × Iic T) := {p | p.2 ≤ p.1.1}
  have hs : MeasurableSet S := measurableSet_le measurable_snd measurable_fst.fst
  have hg : StronglyMeasurable (S.indicator fun p : (Iic T × Ω) × Iic T => r (p.2, p.1.2)) :=
    (hr.comp_measurable (measurable_snd.prodMk measurable_fst.snd)).indicator hs
  apply (hg.integral_prod_right' (ν := μ)).aestronglyMeasurable.congr
  have hswap : ∀ᵐ p ∂P.prod μ, R p.2 p.1 = r (p.2, p.1) :=
    (Measure.measurePreserving_swap (μ := P) (ν := μ)).quasiMeasurePreserving.ae
      (p := fun p => R p.1 p.2 = r p) hR.ae_eq_mk
  have hsec : ∀ᵐ ω ∂P, (fun v => R v ω) =ᵐ[μ] fun v => r (v, ω) :=
    Measure.ae_ae_of_ae_prod hswap
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hsec,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := occupationTimeMeasure T) measurableSet_Ioc)]
    with p hp ht
  change (∫ v, (Iic p.1).indicator (fun v => r (v, p.2)) v ∂μ) = _
  rw [integral_indicator measurableSet_Iic]
  change (∫ v in Iic p.1, r (v, p.2) ∂μ) = _
  rw [Measure.restrict_restrict measurableSet_Iic]
  have hset : Iic p.1 ∩ Ioc a b = Ioc a p.1 := by
    ext v
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
  rw [hset]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hp.symm)

/-- The Poisson stochastic convolutions satisfy the Leibniz identity of H,
Ytildeeq. The derivative is the preceding convolution minus the current one,
and the diagonal supplies the ordinary Brownian increment at the same row. -/
theorem poisson_convolution (hW : IsBrownianVectorOn ℱ 1 T W P) (i : ι) (j : ℤ)
    (a : Iic T) (H : ℝ≥0 → Ω → ℝ)
    (hH : IsContinuousAdaptedOn ℱ T P H)
    (f : elementaryIntegralDomain ℱ T P) (J₀ : Iic T → Ω → ℝ)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ _ : z.1 ≤ T, f.1 z = H z.1 z.2)
    (hJ₀ : IsContinuousBrownianIntegral hW i f J₀) :
    let b : Iic T := ⟨T, le_rfl⟩
    ∃ (F : ℤ → Iic T → elementaryIntegralDomain ℱ T P) (J : ℤ → Iic T → Ω → ℝ),
      (∀ n t, a ≤ t →
        ((F n t).1 =ᵐ[timeProbabilityMeasure T P]
          fun z => deterministicKernelInput (sdPoissonKernel n j) H a t z.1 z.2) ∧
        J n t =ᵐ[P] (brownianIntegralL2 hW i t (F n t) : Ω → ℝ)) ∧
      ∀ᵐ ω ∂P, ∀ n,
        ContinuousOn (fun t => J n t ω) (Icc a b) ∧
        J n a ω = 0 ∧
        (n < j → ∀ t, a ≤ t → J n t ω = 0) ∧
        Integrable (fun v => J (n - 1) v ω - J n v ω) ((occupationTimeMeasure T).restrict (Ioc a b)) ∧
        ∀ t, a ≤ t →
          J n t ω = (if n = j then J₀ t ω - J₀ a ω else 0) +
            ∫ v in Ioc a t, J (n - 1) v ω - J n v ω ∂occupationTimeMeasure T := by
  classical
  have : IsProbabilityMeasure P := hW.probability
  let b : Iic T := ⟨T, le_rfl⟩
  let μ := (occupationTimeMeasure T).restrict (Ioc a b)
  let K := sdPoissonKernel
  let D := fun n t s => K (n - 1) j t s - K n j t s
  have hab : a ≤ b := a.2
  have htab (t : Iic T) (ht : a ≤ t) : t ∈ Icc a b := ⟨ht, t.2⟩
  have hfrep : f.1 =ᵐ[timeProbabilityMeasure T P] fun z => H z.1 z.2 := by
    filter_upwards [hf, ae_timeProbabilityMeasure_mem_Ioc T P] with z hz ht
    exact hz ht.2
  obtain ⟨H', hHH', hpred, hL2⟩ :=
    window_predictable a H (aestronglyMeasurable_predictable_of_continuous_adapted hH) f hfrep
  -- Form the unweighted stopped increment once, to identify the diagonal.
  obtain ⟨g₀, U₀, hg₀, hU₀, hstop⟩ :=
    hJ₀.stopped_interval_provider (fun _ => a) (fun _ => b)
      (isStoppingTime_const ℱ a.1) (isStoppingTime_const ℱ b.1) (fun _ => hab)
  have hleib (n : ℤ) := deterministic_kernel_stochastic_leibniz_core hW i a b hab
    (K n j) (D n) (poisson_c1 n j a.1 b.1) H' hpred hL2
  choose F G g J U R hFG hg hU hJR hR hpath using fun n => (hleib n).2.2.2
  have hfixed (n : ℤ) (t : Iic T) (ht : a ≤ t) :
      ((F n t).1 =ᵐ[timeProbabilityMeasure T P]
        fun z => deterministicKernelInput (K n j) H a t z.1 z.2) ∧
      J n t =ᵐ[P] (brownianIntegralL2 hW i t (F n t) : Ω → ℝ) := by
    refine ⟨?_, (hJR n t (htab t ht)).1⟩
    filter_upwards [(hFG n t (htab t ht)).1, hHH'] with z hz hh
    simp only [hz, deterministicKernelInput, hh]
  have hstart (n : ℤ) : J n a =ᵐ[P] fun _ => 0 := by
    have hFa : F n a = 0 := eq_zero_input _ (by
      filter_upwards [(hfixed n a le_rfl).1] with z hz
      have hn : ¬ (a.1 < z.1 ∧ z.1 ≤ a.1) := fun h => h.1.not_ge h.2
      simpa only [deterministicKernelInput, ite_eq_right hn] using hz)
    apply (hfixed n a le_rfl).2.trans
    rw [hFa, map_zero]
    exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)
  have hbelow (n : ℤ) (hn : n < j) : ∀ᵐ ω ∂P, ∀ t, a ≤ t → J n t ω = 0 := by
    have h₁ : ∀ᵐ ω ∂P, Continuous (fun t : Icc a b => J n t.1 ω) :=
      (hpath n).mono fun _ hw => continuousOn_iff_continuous_domRestrict.mp hw.1
    have h₂ (t : Icc a b) : J n t.1 =ᵐ[P] fun _ => 0 := by
      have hF0 : F n t.1 = 0 := eq_zero_input _ (by
        filter_upwards [(hfixed n t.1 t.2.1).1] with z hz
        simp only [hz, K, deterministicKernelInput, poisson_of_lt hn, zero_mul, ite_self])
      exact (hfixed n t.1 t.2.1).2.trans (by
        rw [hF0, map_zero]
        exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P))
    filter_upwards [ae_forall_eq_of_continuous h₁
      (Eventually.of_forall fun _ => continuous_const) h₂] with ω hw
    exact fun t ht => hw ⟨t, htab t ht⟩
  -- The diagonal integral is a scalar multiple of the same stopped row integral.
  let c : ℤ → ℝ := fun n => if n = j then 1 else 0
  have hdiag (n : ℤ) : g n = c n • g₀ := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hg n, hg₀, Lp.coeFn_smul (c n) g₀.1, hfrep, hHH'] with z hz hgz hs hfz hHz
    change (g n).1 z = (c n • g₀.1) z
    rw [hz, hs, Pi.smul_apply, smul_eq_mul, hgz]
    change (if a.1 < z.1 ∧ z.1 ≤ T then K n j (z.1 : ℝ) (z.1 : ℝ) * H' z.1 z.2 else 0) =
      c n * (if a.1 < z.1 ∧ z.1 ≤ T then f.1 z else 0)
    rw [show K n j (z.1 : ℝ) (z.1 : ℝ) = c n from poisson_diag _ _ _, hfz, hHz]
    split
    · rfl
    · exact (mul_zero _).symm
  have hUeq (n : ℤ) : ∀ᵐ ω ∂P, ∀ t, U n t ω = c n * U₀ t ω := by
    have hs : IsContinuousBrownianIntegral hW i (c n • g₀) (fun t ω => c n * U₀ t ω) := by
      simpa only [zero_smul, add_zero, zero_mul] using hU₀.linear_provider hU₀ (c n) 0
    exact (hU n).indistinguishable_provider ((hdiag n).symm ▸ hs)
  have hboundary (n : ℤ) : ∀ᵐ ω ∂P, ∀ t, a ≤ t →
      U n t ω - U n a ω = if n = j then J₀ t ω - J₀ a ω else 0 := by
    filter_upwards [hUeq n, hstop] with ω hu hs
    intro t ht
    rw [hu, hu, hs t, hs a, min_eq_left (show t ≤ b from t.2), min_eq_right ht,
      min_eq_left hab, min_self, sub_self, mul_zero, sub_zero]
    by_cases hn : n = j <;> simp only [c, hn, ite_true, ite_false, one_mul, zero_mul]
  -- Joint measurability allows the fixed-time comparison to pass under time integration.
  have hJm (n : ℤ) : AEStronglyMeasurable (Function.uncurry (J n)) (μ.prod P) := by
    obtain ⟨V, hmV, hV⟩ := exists_measurable_continuousMap_version
      (fun t => ((hU n).1 t).mono (ℱ.le t.1) le_rfl) (hU n).2.1
    have hm : Measurable (fun p : Iic T × Ω => V p.2 p.1 - V p.2 a) :=
      (continuous_eval.measurable.comp ((hmV.comp measurable_snd).prodMk measurable_fst)).sub
        ((ContinuousMap.measurable_eval a).comp (hmV.comp measurable_snd))
    have hRm := aestronglyMeasurable_cumulative (hR n).aestronglyMeasurable
    apply (hm.aestronglyMeasurable.add hRm).congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hpath n),
      Measure.quasiMeasurePreserving_snd.ae (hstart n),
      Measure.quasiMeasurePreserving_snd.ae hV,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := occupationTimeMeasure T) measurableSet_Ioc)]
      with p hp hz hv ht
    have hh := (hp.2.2 a ⟨le_rfl, hab⟩ p.1 ⟨ht.1.le, ht.2⟩).2
    rw [show J n a p.2 = 0 from hz, sub_zero] at hh
    change V p.2 p.1 - V p.2 a + (∫ v in Ioc a p.1, R n v p.2 ∂occupationTimeMeasure T) = J n p.1 p.2
    rw [hv, hv]
    exact hh.symm
  have hRfixed (n : ℤ) (t : Iic T) (ht : a ≤ t) :
      R n t =ᵐ[P] fun ω => J (n - 1) t ω - J n t ω := by
    have hinput : G n t = F (n - 1) t - F n t := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [(hFG n t (htab t ht)).2, (hFG (n - 1) t (htab t ht)).1,
        (hFG n t (htab t ht)).1, Lp.coeFn_sub (F (n - 1) t).1 (F n t).1]
        with z hg hprev hcur hsub
      change (G n t).1 z = ((F (n - 1) t).1 - (F n t).1) z
      rw [hg, hsub, Pi.sub_apply, hprev, hcur]
      by_cases hz : a.1 < z.1 ∧ z.1 ≤ t.1
      · simp only [deterministicKernelInput, hz, and_self, ite_true, D, sub_mul]
      · simp only [deterministicKernelInput, hz, ite_false, sub_self]
    have hh := (hJR n t (htab t ht)).2
    rw [hinput, map_sub] at hh
    filter_upwards [hh, (hfixed (n - 1) t ht).2, (hfixed n t ht).2,
      Lp.coeFn_sub (brownianIntegralL2 hW i t (F (n - 1) t))
        (brownianIntegralL2 hW i t (F n t))] with ω hω hprev hcur hsub
    rw [hprev, hcur, ← Pi.sub_apply, ← hsub]
    exact hω
  have hRmatch (n : ℤ) : ∀ᵐ ω ∂P,
      (fun t => R n t ω) =ᵐ[μ] fun t => J (n - 1) t ω - J n t ω := by
    have hh := eq_ae_prod_of_sections μ (hR n).aestronglyMeasurable
      ((hJm (n - 1)).sub (hJm n)) (by
        filter_upwards [ae_restrict_mem (μ := occupationTimeMeasure T) measurableSet_Ioc] with t ht
        exact hRfixed n t ht.1.le)
    have hswap : ∀ᵐ p ∂P.prod μ, R n p.2 p.1 = J (n - 1) p.2 p.1 - J n p.2 p.1 :=
      (Measure.measurePreserving_swap (μ := P) (ν := μ)).quasiMeasurePreserving.ae
        (p := fun p => R n p.1 p.2 = J (n - 1) p.1 p.2 - J n p.1 p.2) hh
    exact Measure.ae_ae_of_ae_prod hswap
  refine ⟨F, J, hfixed, ae_all_iff.mpr fun n => ?_⟩
  have hn : ∀ᵐ ω ∂P, n < j → ∀ t, a ≤ t → J n t ω = 0 := by
    by_cases h : n < j
    · exact (hbelow n h).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [hpath n, hstart n, hboundary n, hRmatch n, hn] with ω hp hz hbd hr hl
  refine ⟨hp.1, hz, hl, hp.2.1.congr hr, fun t ht => ?_⟩
  have hh := (hp.2.2 a (htab a le_rfl) t (htab t ht)).2
  rw [show J n a ω = 0 from hz, sub_zero, hbd t ht] at hh
  have hμ : (occupationTimeMeasure T).restrict (Ioc a t) ≤ μ :=
    Measure.restrict_mono (Ioc_subset_Ioc_right (show t ≤ b from t.2)) le_rfl
  exact hh.trans (congrArg (_ + ·) (integral_congr_ae (ae_mono hμ hr)))

end Integrals

/-- The deterministic restart sum in H, Yrep has the drift obtained by
differentiating the Poisson weights and the initial value from their diagonal. -/
theorem poisson_restart_sum {m n : ℤ} {T : ℝ≥0} (a : Iic T)
    (y : Icc m n → ℝ) :
    let b : Iic T := ⟨T, le_rfl⟩
    let S := fun (k : ℤ) (t : Iic T) =>
      ∑ j : Icc m n, sdPoissonKernel k j.1 (t.1 : ℝ) (a.1 : ℝ) * y j
    (∀ k, ContinuousOn (S k) (Icc a b)) ∧
    (∀ j : Icc m n, S j.1 a = y j) ∧
    (∀ k < m, ∀ t, S k t = 0) ∧
    ∀ k t, a ≤ t →
      Integrable (fun v => S (k - 1) v - S k v) ((occupationTimeMeasure T).restrict (Ioc a t)) ∧
      S k t - S k a = ∫ v in Ioc a t, S (k - 1) v - S k v ∂occupationTimeMeasure T := by
  classical
  let b : Iic T := ⟨T, le_rfl⟩
  let S := fun (k : ℤ) (t : Iic T) =>
    ∑ j : Icc m n, sdPoissonKernel k j.1 (t.1 : ℝ) (a.1 : ℝ) * y j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    apply continuousOn_finsetSum
    intro j _
    apply ContinuousOn.mul_const
    have hc : Continuous (fun v : Iic T => ((v.1 : ℝ), (a.1 : ℝ))) := by fun_prop
    exact (poisson_c1 k j.1 a.1 b.1).1.comp hc.continuousOn
      (fun v (hv : v ∈ Icc a b) => ⟨le_rfl, hv.1, hv.2⟩)
  · intro j
    change (∑ i : Icc m n, sdPoissonKernel j.1 i.1 (a.1 : ℝ) (a.1 : ℝ) * y i) = y j
    rw [Finset.sum_eq_single j]
    · rw [poisson_diag, ite_eq_left rfl, one_mul]
    · intro i _ hi
      rw [poisson_diag, ite_eq_right (fun h => hi (Subtype.ext h.symm)), zero_mul]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  · intro k hk t
    exact Finset.sum_eq_zero fun j _ => by rw [poisson_of_lt (hk.trans_le j.2.1), zero_mul]
  · intro k t ht
    have hp (j : Icc m n) := kernel_primitive a b a t ⟨le_rfl, a.2⟩ ⟨ht, t.2⟩
      (sdPoissonKernel k j.1)
      (fun u v => sdPoissonKernel (k - 1) j.1 u v - sdPoissonKernel k j.1 u v)
      (poisson_c1 k j.1 a.1 b.1)
    let d (j : Icc m n) (u : Iic T) :=
      (sdPoissonKernel (k - 1) j.1 (u.1 : ℝ) (a.1 : ℝ) -
        sdPoissonKernel k j.1 (u.1 : ℝ) (a.1 : ℝ)) * y j
    have he (u : Iic T) : (∑ j, d j u) = S (k - 1) u - S k u := by
      simp only [S, d, sub_mul, Finset.sum_sub_distrib]
    have hi (j : Icc m n) : Integrable (d j) ((occupationTimeMeasure T).restrict (Ioc a t)) :=
      (hp j).1.mul_const _
    refine ⟨(integrable_finsetSum _ (fun j _ => hi j)).congr (Eventually.of_forall he), ?_⟩
    change S k t - S k a = ∫ v in Ioc a t, S (k - 1) v - S k v ∂occupationTimeMeasure T
    simp_rw [← he]
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp only [S, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_mul, ← (hp j).2, integral_mul_const]

end KPZHorizon.MildCalculus

end
