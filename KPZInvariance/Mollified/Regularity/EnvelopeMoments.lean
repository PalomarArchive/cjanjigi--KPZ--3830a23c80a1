module

public import KPZInvariance.Mollified.RegularityAux

/-! All positive moments of the compact spatial envelopes in [BI-5.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-- The jointly measurable spatial C¹ logarithmic-weight representative,
its continuous derivative, and the locally integrable process giving that
derivative by the fundamental theorem of calculus; [BI-5.2]. Identification
with the path weight and insertion is almost sure at each fixed start. -/
def IsMollifiedLogWeightC1Representative
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (a D : C(ℝ≥0, ℝ) × Ω → C(ℝ, ℝ))
    (H : ℝ × (C(ℝ≥0, ℝ) × Ω) → ℝ) : Prop :=
  let μ := ν.1.toMeasure.prod P
  Measurable a ∧ Measurable D ∧ Measurable H ∧
  (∀ θ, ContDiff ℝ 1 (a θ)) ∧
  (∀ θ x, HasDerivAt (a θ : ℝ → ℝ) (D θ x) x) ∧
  (∀ᵐ θ ∂μ, ∀ x, IntervalIntegrable (fun y => H (y, θ)) volume 0 x ∧
    D θ x = D θ 0 + ∫ y in 0..x, H (y, θ)) ∧
  (∀ x, ∀ᵐ θ ∂μ,
    a θ x = Real.log (pathWeight S b φ ε s T
      (PathLaws.brownianSegment T x θ.1) θ.2) ∧
    D θ x = GaussianAnalysis.basisSeriesRepresentative b S.W
      (pathKernelDerivative φ ε s T (PathLaws.brownianSegment T x θ.1)) θ.2 +
      mollifiedSlope φ ε (S.B θ.2) (x + θ.1 T))

-- This is literally the representative part of `mollified_logWeight_c1`.
example {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (a D : C(ℝ≥0, ℝ) × Ω → C(ℝ, ℝ))
    (H : ℝ × (C(ℝ≥0, ℝ) × Ω) → ℝ) :
    IsMollifiedLogWeightC1Representative S b φ ε s T ν a D H ↔
      let μ := ν.1.toMeasure.prod P
      Measurable a ∧ Measurable D ∧ Measurable H ∧
      (∀ θ, ContDiff ℝ 1 (a θ)) ∧
      (∀ θ x, HasDerivAt (a θ : ℝ → ℝ) (D θ x) x) ∧
      (∀ᵐ θ ∂μ, ∀ x, IntervalIntegrable (fun y => H (y, θ)) volume 0 x ∧
        D θ x = D θ 0 + ∫ y in 0..x, H (y, θ)) ∧
      (∀ x, ∀ᵐ θ ∂μ,
        a θ x = Real.log (pathWeight S b φ ε s T
          (PathLaws.brownianSegment T x θ.1) θ.2) ∧
        D θ x = GaussianAnalysis.basisSeriesRepresentative b S.W
          (pathKernelDerivative φ ε s T (PathLaws.brownianSegment T x θ.1)) θ.2 +
          mollifiedSlope φ ε (S.B θ.2) (x + θ.1 T)) := Iff.rfl

/-- The guarded graph of the compact fundamental-theorem envelope for
`exp (p * a)` on `[-n,n]`, anchored at zero; [BI-5.2]. -/
def IsCompactExpEnvelope (a D : ℝ → ℝ) (p : {p : ℝ // 0 < p})
    (n : ℕ) (e : ℝ) : Prop :=
  IntegrableOn (fun x => p.1 * Real.exp (p.1 * a x) * |D x|) (Icc (-(n : ℝ)) n) ∧
  e = Real.exp (p.1 * a 0) +
    ∫ x in Icc (-(n : ℝ)) n, p.1 * Real.exp (p.1 * a x) * |D x|

/-- The guarded graph of the compact fundamental-theorem envelope for
`|D|` on `[-n,n]`, anchored at zero; [BI-5.2]. -/
def IsCompactDerivativeEnvelope (D H : ℝ → ℝ) (n : ℕ) (b : ℝ) : Prop :=
  IntegrableOn (fun x => |H x|) (Icc (-(n : ℝ)) n) ∧
  b = |D 0| + ∫ x in Icc (-(n : ℝ)) n, |H x|

private theorem memLp_exp_mul {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (a : Θ → ℝ) (ma : Measurable a) (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q)
    (h : MemLp (fun θ => Real.exp (a θ)) (ENNReal.ofReal (p * q)) μ) :
    MemLp (fun θ => Real.exp (p * a θ)) (ENNReal.ofReal q) μ := by
  have hi := h.integrable_norm_rpow (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hp hq)))
    ENNReal.ofReal_ne_top
  apply (integrable_norm_rpow_iff (ma.const_mul p).exp.aestronglyMeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top).mp
  convert hi using 1
  funext θ
  rw [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (mul_pos hp hq).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  congr 1
  ring

/-- On the common reference-path and environment space, the logarithmic weight
`a`, its continuous derivative `D`, and its second-derivative process `H` admit
compact envelopes with every positive real moment; [BI-5.2]. The same witnesses
satisfy the characterization in `mollified_logWeight_c1`.

For each positive `p`, `E p n` is the fundamental-theorem envelope for
`exp (p * a)` on `[-n,n]`, anchored at zero, and `B n` bounds `|D|` there.
At `p = 1` their formulas are those used in `c1_weight_envelopes`, with
`L = exp a`, on these same spatial representatives. Their spatial integrals
are asserted integrable before their formulas are used. -/
theorem mollified_logWeight_compact_envelope_moments
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    let μ := ν.1.toMeasure.prod P
    ∃ a D : C(ℝ≥0, ℝ) × Ω → C(ℝ, ℝ),
      ∃ H : ℝ × (C(ℝ≥0, ℝ) × Ω) → ℝ,
        ∃ E : {p : ℝ // 0 < p} → ℕ → C(ℝ≥0, ℝ) × Ω → ℝ,
          ∃ B : ℕ → C(ℝ≥0, ℝ) × Ω → ℝ,
      IsMollifiedLogWeightC1Representative S b φ ε s T ν a D H ∧
      MemLp (fun θ => D θ 0) 2 μ ∧
      (∀ n : ℕ, MemLp (fun q => D q.2 q.1) 4
          ((volume.restrict (Icc (-(n : ℝ)) n)).prod μ) ∧
        MemLp H 2 ((volume.restrict (Icc (-(n : ℝ)) n)).prod μ)) ∧
      (∀ p n, Measurable (E p n)) ∧ (∀ n, Measurable (B n)) ∧
      (∀ (p : {p : ℝ // 0 < p}) (n : ℕ), ∀ᵐ θ ∂μ,
        IsCompactExpEnvelope (a θ) (D θ) p n (E p n θ) ∧
        IsCompactDerivativeEnvelope (D θ) (fun x => H (x, θ)) n (B n θ) ∧
        ∀ x ∈ Icc (-(n : ℝ)) n,
          Real.exp (p.1 * a θ x) ≤ E p n θ ∧ |D θ x| ≤ B n θ) ∧
      (∀ (p : {p : ℝ // 0 < p}) (n : ℕ) (q : ℝ), 0 < q →
        Integrable (fun θ => |E p n θ| ^ q) μ ∧
        Integrable (fun θ => |B n θ| ^ q) μ) ∧
      (∀ n, Integrable (E ⟨1, zero_lt_one⟩ n) μ ∧
        Integrable (fun θ => E ⟨1, zero_lt_one⟩ n θ * B n θ) μ) := by
  -- Retain one common spatial representative throughout the moment estimates.
  obtain ⟨a, D, H, ma, mD, mH, ha, hd, hprim, hr, hD₀, hloc⟩ :=
    mollified_logWeight_c1_all_moments P S b φ ε s T ν
  let μ := ν.1.toMeasure.prod P
  let L := fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => Real.exp (a z.2 z.1)
  have mL : Measurable L :=
    (continuous_eval.measurable.comp ((ma.comp measurable_snd).prodMk measurable_fst)).exp
  have mDf : Measurable (fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => D z.2 z.1) :=
    continuous_eval.measurable.comp ((mD.comp measurable_snd).prodMk measurable_fst)
  let R := fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => pathWeight S b φ ε s T
    (PathLaws.brownianSegment T z.1 z.2.1) z.2.2
  have mR : Measurable R := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1.comp
    (f := fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => (PathLaws.brownianSegment T z.1 z.2.1, z.2.2))
    (((continuous_brownianSegment_joint T).measurable.comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have hrL (x : ℝ) : (fun θ => L (x, θ)) =ᵐ[μ] fun θ => R (x, θ) :=
    (hr x).mono fun θ hθ => by
      change Real.exp (a θ x) = R (x, θ)
      rw [hθ.1, Real.exp_log ((pathWeight_joint_provider P S b φ ε s T).2.2.2.2 _ _).2.1]
  have hrLp : L =ᵐ[(volume : Measure ℝ).prod μ] R :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mL mR)).mpr (Filter.Eventually.of_forall hrL)
  -- The Gaussian insertion estimates and Wiener endpoint integration give every weight moment.
  have hL₀ (q : ℝ) (hq : 0 < q) : MemLp (fun θ => L (0, θ)) (ENNReal.ofReal q) μ :=
    (memLp_congr_ae (hrL 0)).mpr ((reference_weight_spatial_memLp P S b φ ε hε s T hT ν q hq).1 0)
  have hLloc (q : ℝ) (hq : 0 < q) (n : ℕ) : MemLp L (ENNReal.ofReal q)
      ((volume.restrict (Icc (-(n : ℝ)) n)).prod μ) :=
    (memLp_congr_ae (hrLp.filter_mono (ae_mono
      (Measure.prod_mono Measure.restrict_le_self le_rfl)))).mpr
      ((reference_weight_spatial_memLp P S b φ ε hε s T hT ν q hq).2 n)
  let F := fun (p : {p : ℝ // 0 < p}) (z : ℝ × (C(ℝ≥0, ℝ) × Ω)) => Real.exp (p.1 * a z.2 z.1)
  have mF (p : {p : ℝ // 0 < p}) : Measurable (F p) :=
    ((continuous_eval.measurable.comp ((ma.comp measurable_snd).prodMk measurable_fst)).const_mul p.1).exp
  have hF₀ (p : {p : ℝ // 0 < p}) (q : ℝ) (hq : 0 < q) :
      MemLp (fun θ => F p (0, θ)) (ENNReal.ofReal q) μ :=
    memLp_exp_mul μ (fun θ => a θ 0) ((ContinuousMap.measurable_eval 0).comp ma)
      p.1 q p.2 hq (hL₀ (p.1 * q) (mul_pos p.2 hq))
  have hFloc (p : {p : ℝ // 0 < p}) (q : ℝ) (hq : 0 < q) (n : ℕ) :
      MemLp (F p) (ENNReal.ofReal q) ((volume.restrict (Icc (-(n : ℝ)) n)).prod μ) :=
    memLp_exp_mul _ (fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => a z.2 z.1)
      (continuous_eval.measurable.comp ((ma.comp measurable_snd).prodMk measurable_fst))
      p.1 q p.2 hq (hLloc (p.1 * q) (mul_pos p.2 hq) n)
  -- Integrate the absolute spatial derivatives to form the two compact envelopes.
  let E := fun (p : {p : ℝ // 0 < p}) (n : ℕ) θ => F p (0, θ) +
    ∫ x in Icc (-(n : ℝ)) n, |p.1 * F p (x, θ) * D θ x|
  let B := fun (n : ℕ) θ => |D θ 0| + ∫ x in Icc (-(n : ℝ)) n, |H (x, θ)|
  have mE (p : {p : ℝ // 0 < p}) (n : ℕ) : Measurable (E p n) :=
    ((mF p).comp (f := fun θ => (0, θ)) measurable_prodMk_left).add
      ((((mF p).const_mul p.1).mul mDf).norm.stronglyMeasurable.integral_prod_left'.measurable)
  have mB (n : ℕ) : Measurable (B n) :=
    (((ContinuousMap.measurable_eval 0).comp mD).norm).add
      mH.norm.stronglyMeasurable.integral_prod_left'.measurable
  have hEp (p : {p : ℝ // 0 < p}) (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
      MemLp (E p n) (ENNReal.ofReal q) μ := by
    let ρ := (volume : Measure ℝ).restrict (Icc (-(n : ℝ)) n)
    have : IsFiniteMeasure ρ := ⟨by simpa only [ρ, Measure.restrict_apply_univ] using
      (isCompact_Icc (a := -(n : ℝ)) (b := n)).measure_lt_top⟩
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have : ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q))
        (ENNReal.ofReal q) := ENNReal.HolderTriple.of_toReal (by
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * q), ENNReal.toReal_ofReal hq0.le]
      refine ⟨?_, by positivity, by positivity⟩
      field_simp
      ring)
    have hprod : MemLp (fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => p.1 * F p z * D z.2 z.1)
        (ENNReal.ofReal q) (ρ.prod μ) := by
      simpa only [ρ, Pi.mul_apply, mul_assoc] using ((hFloc p (2 * q) (by positivity) n).mul
        (hloc (2 * q) (by positivity) n).1).const_mul p.1
    exact (hF₀ p q hq0).add ((finite_abs_integral_memLp ρ μ _
      (((mF p).const_mul p.1).mul mDf) q hq hprod).2)
  have hBp (n : ℕ) (q : ℝ) (hq : 1 ≤ q) : MemLp (B n) (ENNReal.ofReal q) μ := by
    let ρ := (volume : Measure ℝ).restrict (Icc (-(n : ℝ)) n)
    have : IsFiniteMeasure ρ := ⟨by simpa only [ρ, Measure.restrict_apply_univ] using
      (isCompact_Icc (a := -(n : ℝ)) (b := n)).measure_lt_top⟩
    have hnorm : MemLp (fun θ => |D θ 0|) (ENNReal.ofReal q) μ := by
      simpa only [Real.norm_eq_abs] using (hD₀ q (zero_lt_one.trans_le hq)).norm
    exact hnorm.add ((finite_abs_integral_memLp ρ μ H mH q hq (hloc q (zero_lt_one.trans_le hq) n).2).2)
  refine ⟨a, D, H, E, B, ⟨ma, mD, mH, ha, hd, hprim, hr⟩, ?_, ?_, mE, mB, ?_, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_ofNat] using hD₀ 2 (by norm_num)
  · intro n
    exact ⟨by simpa only [ENNReal.ofReal_ofNat] using (hloc 4 (by norm_num) n).1,
      by simpa only [ENNReal.ofReal_ofNat] using (hloc 2 (by norm_num) n).2⟩
  · intro p n
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-(n : ℝ)) n)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        (isCompact_Icc (a := -(n : ℝ)) (b := n)).measure_lt_top⟩
    have hiH := ((hloc 2 (by norm_num) n).2.integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2)).prod_left_ae
    filter_upwards [hprim, hiH] with θ hp hi
    have hc : Continuous (fun x => p.1 * F p (x, θ) * D θ x) := by
      dsimp only [F]
      fun_prop
    have hder (x : ℝ) : HasDerivAt (fun y => F p (y, θ))
        (p.1 * F p (x, θ) * D θ x) x := by
      convert ((hd θ x).const_mul p.1).exp using 1
      dsimp only [F]
      ring
    have hpF (x : ℝ) : F p (x, θ) = F p (0, θ) +
        ∫ y in 0..x, p.1 * F p (y, θ) * D θ y := by
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)
        (hc.intervalIntegrable 0 x)
      linarith only [hh]
    refine ⟨⟨?_, ?_⟩, ⟨by
      change Integrable (fun x => |H (x, θ)|) (volume.restrict (Icc (-(n : ℝ)) n))
      simpa only [Real.norm_eq_abs] using hi.norm, rfl⟩, ?_⟩
    · have hcabs : Continuous (fun x => p.1 * Real.exp (p.1 * a θ x) * |D θ x|) := by fun_prop
      exact hcabs.integrableOn_Icc
    · dsimp only [E, F]
      simp only [abs_mul, abs_of_pos p.2, abs_of_pos (Real.exp_pos _)]
    · intro x hx
      have hbound := primitive_abs_bound (Nat.cast_nonneg n) hc.integrableOn_Icc
        (fun y _ => hpF y) hx
      exact ⟨by simpa only [E, F, abs_of_pos (Real.exp_pos _)] using hbound,
        primitive_abs_bound (Nat.cast_nonneg n) hi (fun y _ => (hp y).2) hx⟩
  · intro p n q hq
    -- Monotonicity on the probability space also includes exponents below one.
    have hEq := (hEp p n (max 1 q) (le_max_left _ _)).mono_exponent
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    have hBq := (hBp n (max 1 q) (le_max_left _ _)).mono_exponent
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    exact ⟨by simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
        hEq.integrable_norm_rpow (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top,
      by simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
        hBq.integrable_norm_rpow (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top⟩
  · intro n
    have he : MemLp (E ⟨1, zero_lt_one⟩ n) 2 μ := by
      simpa only [ENNReal.ofReal_ofNat] using hEp ⟨1, zero_lt_one⟩ n 2 (by norm_num)
    have hb : MemLp (B n) 2 μ := by
      simpa only [ENNReal.ofReal_ofNat] using hBp n 2 (by norm_num)
    exact ⟨he.integrable (by norm_num), he.integrable_mul hb⟩


end KPZInvariance
