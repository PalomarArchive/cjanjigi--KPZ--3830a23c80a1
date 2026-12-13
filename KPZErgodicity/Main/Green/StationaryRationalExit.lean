module

public import KPZErgodicity.Main.Green.StationaryRationalHeight
public import KPZErgodicity.Main.Busemann.BrownianExitDecay
import GreensCDRP.KMG.Provider.StrictTotalPositivity

@[expose] public section

namespace KPZErgodicity

-- The common height constant cancels, leaving half the positive squared tilt gap.
private theorem stationary_exit_rate_gaps (a lam η : ℝ) (hη : 0 < η) :
    (a + (lam + η) ^ 2 / 2) - (a + lam ^ 2 / 2) < η * (lam + η) ∧
    (a + (lam - η) ^ 2 / 2) - (a + lam ^ 2 / 2) < -η * (lam - η) := by
  -- The two quadratic differences each leave the same positive square.
  have hs : 0 < η ^ 2 := sq_pos_of_pos hη
  constructor <;> nlinarith only [hs]

-- Restrict a measurable full product event to a measurable strict-positivity event.
private theorem stationary_exit_event
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (BM : MeasureTheory.Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM]
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : ∀ᵐ ω ∂P, GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z ω))
    (F : Set (BrownianStartSample Ω)) (hFm : MeasurableSet F)
    (hF : P.prod BM F = 1) :
    ∃ E : Set (BrownianStartSample Ω), MeasurableSet E ∧ P.prod BM E = 1 ∧
      E ⊆ F ∧ ∀ p ∈ E, GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z p.1) := by
  classical
  let μ := P.prod BM
  -- Pull back the almost-sure Green property to the product sample space.
  have hz : ∀ᵐ p ∂μ, GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z p.1) :=
    (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)).ae hZ
  obtain ⟨N, hNsub, hNm, hNzero⟩ := MeasureTheory.exists_measurable_superset_of_null
    (MeasureTheory.ae_iff.1 hz)
  refine ⟨F ∩ Nᶜ, hFm.inter hNm.compl, ?_, Set.inter_subset_left, ?_⟩
  · have hf : μ Fᶜ = 0 := by
      rw [MeasureTheory.measure_compl hFm (MeasureTheory.measure_ne_top μ F), hF,
        MeasureTheory.measure_univ]
      simp
    have he : μ (F ∩ Nᶜ)ᶜ = 0 := by
      rw [Set.compl_inter, compl_compl]
      exact MeasureTheory.measure_union_null hf hNzero
    simpa using MeasureTheory.measure_of_measure_compl_eq_zero he
  · intro p hp
    by_contra hbad
    exact hp.2 (hNsub hbad)

-- The three physical height limits imply both closed-tail limits on any
-- admissible common suffix. The endpoint and Green field remain unchanged.
private theorem stationary_exit_of_height_limits
    (z : ℕ → GreensCDRP.NormalizedGreenFunction) (B : ℕ → C(ℝ, ℝ))
    (S t x d : ℕ → ℝ) (hst : ∀ n, S n < t n)
    (v₀ vm vp : ℕ → BrownianStartSolution) (a lam η : ℝ)
    (hd : ∀ n, 0 < d n) (hdlim : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hz : ∀ n, GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (z n))
    (hη : 0 < η)
    (h₀ : ∀ n, is_brownian_start_solution (z n) (B n) lam (S n) (v₀ n))
    (hm : ∀ n, is_brownian_start_solution (z n) (B n) (lam - η) (S n) (vm n))
    (hp : ∀ n, is_brownian_start_solution (z n) (B n) (lam + η) (S n) (vp n))
    (hlim₀ : Filter.Tendsto (fun n => Real.log (brownianStartValue (S n) (v₀ n)
      (t n) (hst n).le (x n)) / d n) Filter.atTop (nhds (a + lam ^ 2 / 2)))
    (hlimm : Filter.Tendsto (fun n => Real.log (brownianStartValue (S n) (vm n)
      (t n) (hst n).le (x n)) / d n) Filter.atTop (nhds (a + (lam - η) ^ 2 / 2)))
    (hlimp : Filter.Tendsto (fun n => Real.log (brownianStartValue (S n) (vp n)
      (t n) (hst n).le (x n)) / d n) Filter.atTop (nhds (a + (lam + η) ^ 2 / 2))) :
    (∀ n, MeasureTheory.IntegrableOn (fun y =>
      AppendixC.green (z n) (S n) y (t n) (x n) (hst n) * Real.exp (B n y + lam*y))
        (Set.Ici ((lam + η) * d n)) ∧
      MeasureTheory.IntegrableOn (fun y =>
      AppendixC.green (z n) (S n) y (t n) (x n) (hst n) * Real.exp (B n y + lam*y))
        (Set.Iic ((lam - η) * d n))) ∧
    Filter.Tendsto (fun n => (∫ y in Set.Ici ((lam + η) * d n),
      AppendixC.green (z n) (S n) y (t n) (x n) (hst n) *
        Real.exp (B n y + lam*y)) /
      brownianStartValue (S n) (v₀ n) (t n) (hst n).le (x n)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => (∫ y in Set.Iic ((lam - η) * d n),
      AppendixC.green (z n) (S n) y (t n) (x n) (hst n) *
        Real.exp (B n y + lam*y)) /
      brownianStartValue (S n) (v₀ n) (t n) (hst n).le (x n)) Filter.atTop (nhds 0) := by
  -- Use the same sample and three rates in the strict two-sided comparison.
  have hgaps := stationary_exit_rate_gaps a lam η hη
  have hdecay := brownian_start_exit_tail_decay z B S t x d hst v₀ vm vp lam η
    (lam - η) (lam + η) (a + lam ^ 2 / 2) (a + (lam - η) ^ 2 / 2)
    (a + (lam + η) ^ 2 / 2) hd hz hη h₀ hm hp hlim₀ hlimm hlimp hgaps.1 hgaps.2
  obtain ⟨c, hc, hbound⟩ := hdecay.2
  -- Retain the integrability certificates of the exact closed tails.
  refine ⟨fun n => ⟨(hdecay.1 n).1, (hdecay.1 n).2.1⟩, ?_⟩
  -- Nonnegativity and the shared exponential bound force both ratios to zero.
  constructor
  · apply brownian_exit_bound_tendsto_zero _ _ c hc hdlim
    filter_upwards [hbound] with n hn
    exact ⟨(hdecay.1 n).2.2.2.1, hn.1⟩
  · apply brownian_exit_bound_tendsto_zero _ _ c hc hdlim
    filter_upwards [hbound] with n hn
    exact ⟨(hdecay.1 n).2.2.2.2, hn.2⟩

-- A deterministic suffix makes every start earlier than a fixed endpoint,
-- even when that endpoint is negative, without changing the subsequence.
private theorem stationary_exit_physical_suffix (u : ℕ → ℕ) (hu : StrictMono u) (t : ℝ) :
    ∃ N : ℕ, (∀ k : ℕ, 1 ≤ (u (k + N) : ℝ) + t ∧
        max 1 ((u (k + N) : ℝ) + t) = (u (k + N) : ℝ) + t ∧
        t - max 1 ((u (k + N) : ℝ) + t) = -(u (k + N) : ℝ)) ∧
      Filter.Tendsto (fun k : ℕ => (u (k + N) : ℝ) + t) Filter.atTop Filter.atTop := by
  -- Strict monotonicity forces natural starts past every fixed negative time.
  have hdiv : Filter.Tendsto (fun k : ℕ => (u k : ℝ) + t) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop t
      tendsto_natCast_atTop_atTop).comp hu.tendsto_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hdiv.eventually (Filter.eventually_ge_atTop 1))
  refine ⟨N, ?_, ?_⟩
  · intro k
    have hk := hN (k + N) (Nat.le_add_left N k)
    refine ⟨hk, max_eq_right hk, ?_⟩
    rw [max_eq_right hk]
    ring
  · exact hdiv.comp (Filter.tendsto_add_atTop_nat N)

-- A fixed finite shift does not change a limit along the original subsequence.
private theorem stationary_exit_transfer_suffix (f : ℕ → ℝ) (N : ℕ)
    (h : Filter.Tendsto (fun k => f (k + N)) Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  -- Addition by a fixed natural number has the same atTop filter.
  exact (Filter.tendsto_add_atTop_iff_nat N).1 h

/-- The accepted `exists_stationary_rational_height_subsequence` gives one physical
family and subsequence; `brownian_start_exit_tail_decay` gives both closed-tail
limits on the same full event, using strict total positivity from
`GreensCDRP.Provider.greenFunction_strict_total_positivity_ae`. -/
theorem exists_stationary_rational_exit_subsequence
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : MeasureTheory.Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ (V : BrownianStartFamily HermiteSobolev.HDual) (u : ℕ → ℕ)
      (E : Set (BrownianStartSample HermiteSobolev.HDual)),
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample HermiteSobolev.HDual => V q.1 q.2) ∧
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p)) ∧
      MeasureTheory.Integrable (fun p =>
        Real.log (brownianStartValue 0 (V (0, 0) p) 1 (by norm_num) 0) -
        Real.log (brownianStartValue 0 (V (0, 0) p) 0 (by norm_num) 0)) (P.1.prod BM) ∧
      StrictMono u ∧ MeasurableSet E ∧ P.1.prod BM E = 1 ∧
      (∀ p ∈ E, ∀ (n : ℕ) (lam : ℚ),
        is_brownian_start_solution (Z p.1) p.2 (lam : ℝ) (-(n : ℝ))
          (V (-(n : ℝ), (lam : ℝ)) p)) ∧
      (∀ p ∈ E, GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z p.1)) ∧
      (∀ p ∈ E, ∀ (lam t x : ℚ),
        let d : ℕ → ℝ := fun n => max 1 ((n : ℝ) + (t : ℝ))
        let s : ℕ → ℝ := fun n => (t : ℝ) - d n
        let a := ∫ p, Real.log (brownianStartValue 0 (V (0, 0) p) 1 (by norm_num) 0) -
          Real.log (brownianStartValue 0 (V (0, 0) p) 0 (by norm_num) 0) ∂P.1.prod BM
        (∀ᶠ k in Filter.atTop, s (u k) = -(u k : ℝ) ∧
          d (u k) = (u k : ℝ) + (t : ℝ)) ∧
        Filter.Tendsto (fun k => Real.log (brownianStartValue (s (u k))
          (V (s (u k), (lam : ℝ)) p) (s (u k) + d (u k))
          (le_add_of_nonneg_right (le_trans (by norm_num : (0 : ℝ) ≤ 1)
            (le_max_left _ _))) (x : ℝ)) / d (u k))
          Filter.atTop (nhds (a + (lam : ℝ) ^ 2 / 2))) ∧
      ∀ p ∈ E, ∀ (lam t x η : ℚ), 0 < η →
        let S : ℕ → ℝ := fun k => -(u k : ℝ)
        let d : ℕ → ℝ := fun k => (t : ℝ) - S k
        (∀ k (h : S k < (t : ℝ)),
          MeasureTheory.IntegrableOn (fun y =>
            AppendixC.green (Z p.1) (S k) y (t : ℝ) (x : ℝ) h *
              Real.exp (p.2 y + (lam : ℝ) * y))
            (Set.Ici (((lam : ℝ) + (η : ℝ)) * d k)) ∧
          MeasureTheory.IntegrableOn (fun y =>
            AppendixC.green (Z p.1) (S k) y (t : ℝ) (x : ℝ) h *
              Real.exp (p.2 y + (lam : ℝ) * y))
            (Set.Iic (((lam : ℝ) - (η : ℝ)) * d k)) ∧
          0 < brownianStartValue (S k) (V (S k, (lam : ℝ)) p)
            (t : ℝ) h.le (x : ℝ)) ∧
        Filter.Tendsto (fun k => if h : S k < (t : ℝ) then
          (∫ y in Set.Ici (((lam : ℝ) + (η : ℝ)) * d k),
            AppendixC.green (Z p.1) (S k) y (t : ℝ) (x : ℝ) h *
              Real.exp (p.2 y + (lam : ℝ) * y)) /
            brownianStartValue (S k) (V (S k, (lam : ℝ)) p) (t : ℝ) h.le (x : ℝ)
          else 0) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k => if h : S k < (t : ℝ) then
          (∫ y in Set.Iic (((lam : ℝ) - (η : ℝ)) * d k),
            AppendixC.green (Z p.1) (S k) y (t : ℝ) (x : ℝ) h *
              Real.exp (p.2 y + (lam : ℝ) * y)) /
            brownianStartValue (S k) (V (S k, (lam : ℝ)) p) (t : ℝ) h.le (x : ℝ)
          else 0) Filter.atTop (nhds 0) := by
  classical
  let : MeasureTheory.IsProbabilityMeasure P.1 := P.property.1
  -- Keep the actual family, subsequence, and height event supplied by the provider.
  obtain ⟨V, u, F, hVm, hV, ha, hu, hFm, hFfull, hsol, hheight⟩ :=
    exists_stationary_rational_height_subsequence ι U R P W hW hrecall Z hZ BM hBM
  obtain ⟨E, hEm, hEfull, hEF, hTP⟩ := stationary_exit_event P.1 BM Z
    (GreensCDRP.Provider.greenFunction_strict_total_positivity_ae _ P.1 W hW Z hZ)
    F hFm hFfull
  refine ⟨V, u, E, hVm, hV, ha, hu, hEm, hEfull,
    fun p hp => hsol p (hEF hp), hTP, fun p hp => hheight p (hEF hp), ?_⟩
  intro p hp lam t x η hη
  dsimp only
  -- Physical endpoint certificates also cover every admissible original index.
  refine ⟨?_, ?_⟩
  · intro k h
    have hc := brownian_exit_partition_certificates (Z p.1) p.2 (lam : ℝ)
      (-(u k : ℝ)) (t : ℝ) (x : ℝ) h (V (-(u k : ℝ), (lam : ℝ)) p)
      (hsol p (hEF hp) (u k) lam)
    exact ⟨hc.1.integrableOn, hc.1.integrableOn, hc.2.1⟩
  -- One deterministic suffix works for all three tilts at this fixed endpoint.
  obtain ⟨N, hN, hdlim⟩ := stationary_exit_physical_suffix u hu (t : ℝ)
  let S (k : ℕ) : ℝ := -(u (k + N) : ℝ)
  let d (k : ℕ) : ℝ := (u (k + N) : ℝ) + (t : ℝ)
  have hd (k : ℕ) : 0 < d k := lt_of_lt_of_le (by norm_num) (hN k).1
  have hst (k : ℕ) : S k < (t : ℝ) := by
    have hk := hd k
    dsimp [S, d] at *
    linarith only [hk]
  let a := ∫ p, Real.log (brownianStartValue 0 (V (0, 0) p) 1 (by norm_num) 0) -
    Real.log (brownianStartValue 0 (V (0, 0) p) 0 (by norm_num) 0) ∂P.1.prod BM
  -- Eventual equality removes the provider's positive-duration totalization.
  have hlim (l : ℚ) : Filter.Tendsto (fun k =>
      Real.log (brownianStartValue (S k) (V (S k, (l : ℝ)) p)
        (t : ℝ) (hst k).le (x : ℝ)) / d k)
      Filter.atTop (nhds (a + (l : ℝ) ^ 2 / 2)) := by
    have hh := ((hheight p (hEF hp) l t x).2).comp (Filter.tendsto_add_atTop_nat N)
    apply hh.congr'
    exact Filter.Eventually.of_forall fun k => by
      dsimp [S, d]
      simp only [neg_add_cancel_left, (hN k).2.1,
        (show (t : ℝ) - ((u (k + N) : ℝ) + t) = -(u (k + N) : ℝ) by ring)]
  have hm (k : ℕ) : is_brownian_start_solution (Z p.1) p.2
      ((lam : ℝ) - (η : ℝ)) (S k) (V (S k, (lam : ℝ) - (η : ℝ)) p) := by
    simpa only [Rat.cast_sub] using hsol p (hEF hp) (u (k + N)) (lam - η)
  have hp' (k : ℕ) : is_brownian_start_solution (Z p.1) p.2
      ((lam : ℝ) + (η : ℝ)) (S k) (V (S k, (lam : ℝ) + (η : ℝ)) p) := by
    simpa only [Rat.cast_add] using hsol p (hEF hp) (u (k + N)) (lam + η)
  -- The shared a cancels in both strict rate gaps, on this very same sample.
  have htails := stationary_exit_of_height_limits (fun _ => Z p.1) (fun _ => p.2)
    S (fun _ => (t : ℝ)) (fun _ => (x : ℝ)) d hst
    (fun k => V (S k, (lam : ℝ)) p)
    (fun k => V (S k, (lam : ℝ) - (η : ℝ)) p)
    (fun k => V (S k, (lam : ℝ) + (η : ℝ)) p)
    a (lam : ℝ) (η : ℝ) hd hdlim (fun _ => hTP p hp)
    (by exact_mod_cast hη)
    (fun k => hsol p (hEF hp) (u (k + N)) lam) hm hp' (hlim lam)
    (by simpa only [Rat.cast_sub] using hlim (lam - η))
    (by simpa only [Rat.cast_add] using hlim (lam + η))
  -- Restore the original u; only finitely many inadmissible terms were zeroed.
  constructor
  · apply stationary_exit_transfer_suffix _ N
    convert htails.2.1 using 1
    funext k
    dsimp only [S] at hst
    simp only [dite_eq_left (hst k)]
    simp only [d, S, sub_neg_eq_add, add_comm]
  · apply stationary_exit_transfer_suffix _ N
    convert htails.2.2 using 1
    funext k
    dsimp only [S] at hst
    simp only [dite_eq_left (hst k)]
    simp only [d, S, sub_neg_eq_add, add_comm]

end KPZErgodicity
