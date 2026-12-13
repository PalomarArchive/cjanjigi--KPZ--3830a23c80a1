module

public import KPZHorizon.OCY.Picard
public import KPZHorizon.Frozen.OCY.Chaos.SdChaosRemainder
public import KPZHorizon.OCY.ChaosCompositionSum
public import GaussianAnalysis.MultipleIntegral.ExponentialAux
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory PathLaws GaussianAnalysis
open PathLaws.Polymer.SemiDiscrete PathLaws.StochasticIntegral
open scoped NNReal ENNReal Topology

namespace KPZHorizon.Picard

/-- The local second moments of all forward rows have the same envelope on
a bounded strip. This supplies the initial remainder bound in H, OCYchaos
with KH-E41, using the moment estimate in KH-E37. -/
theorem forward_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (x : ℝ)
    (T : ℝ≥0) (j : Icc mn.1.1 mn.1.2) (u : ℝ≥0) (hu : u ≤ T) :
    Integrable (fun ω => ySdForward B γ mn j x u ω ^ 2) P ∧
    (∫ ω, ySdForward B γ mn j x u ω ^ 2 ∂P) ≤ Real.exp (γ.1 ^ 2 * (T : ℝ)) := by
  let nj : LevelInterval := ⟨(mn.1.1, j.1), j.2.1⟩
  let xy : OrderedEndpoints := ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩
  obtain ⟨_, hY, hnorm⟩ := ySd_l2_bound_impl P B hBmeas hB hindep γ nj xy
  change Integrable (fun ω => ySdForward B γ mn j x u ω ^ 2) P at hY
  change Real.sqrt (∫ ω, ySdForward B γ mn j x u ω ^ 2 ∂P) ≤
    Real.exp (γ.1 ^ 2 * (x + (u : ℝ) - x) / 2) *
      PathLaws.Poisson.q (j.1 - mn.1.1) (x + (u : ℝ) - x) at hnorm
  rw [add_sub_cancel_left] at hnorm
  have hq : PathLaws.Poisson.q (j.1 - mn.1.1) (u : ℝ) ≤ 1 := by
    have hf := PathLaws.Poisson.q_formula (j.1 - mn.1.1) (u : ℝ)
      (sub_nonneg.mpr j.2.1) u.2
    rw [hf, mul_div_assoc]
    calc
      _ ≤ Real.exp (-(u : ℝ)) * Real.exp (u : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ u.2 _)
          (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hbound : Real.sqrt (∫ ω, ySdForward B γ mn j x u ω ^ 2 ∂P) ≤
      Real.exp (γ.1 ^ 2 * (T : ℝ) / 2) := calc
    _ ≤ _ := hnorm
    _ ≤ Real.exp (γ.1 ^ 2 * (u : ℝ) / 2) := mul_le_of_le_one_right (Real.exp_nonneg _) hq
    _ ≤ _ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) (sq_nonneg _)) (by norm_num))
  refine ⟨hY, ?_⟩
  have h := (Real.sqrt_le_iff.mp hbound).2
  rwa [← Real.exp_nat_mul, Nat.cast_ofNat, show (2 : ℝ) * (γ.1 ^ 2 * (T : ℝ) / 2) =
    γ.1 ^ 2 * (T : ℝ) by ring] at h

/-- The factorial remainder forces the orthogonal Picard series to converge
to the solution and gives the termwise second-moment formula in H, Ygamma2. -/
theorem hasSum_and_variance_of_factorial_remainder
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Y : H) (v : ℕ → H) (M A : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (horth : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0)
    (hrem : ∀ k, ‖Y - ∑ i ∈ Finset.range k, v i‖ ^ 2 ≤ M * A ^ k / (k.factorial : ℝ)) :
    HasSum v Y ∧ HasSum (fun k => ‖v k‖ ^ 2) (‖Y‖ ^ 2) := by
  let S (k : ℕ) := ∑ i ∈ Finset.range k, v i
  let b (k : ℕ) := Real.sqrt M * Real.sqrt (A ^ k / (k.factorial : ℝ))
  have hmajor : Summable b :=
    (GaussianAnalysis.summable_sqrt_pow_div_factorial A hA).mul_left _
  have hb (k : ℕ) : ‖Y - S k‖ ≤ b k := by
    dsimp only [b]
    rw [← Real.sqrt_sq (norm_nonneg (Y - S k)), ← Real.sqrt_mul hM]
    apply Real.sqrt_le_sqrt
    simpa only [mul_div_assoc] using hrem k
  -- The difference between successive prefixes is the next coefficient.
  have hnorm : Summable (fun k => ‖v k‖) := by
    refine (hmajor.add ((summable_nat_add_iff 1).2 hmajor)).of_norm_bounded ?_
    intro k
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hv : v k = (Y - S k) - (Y - S (k + 1)) := by
      rw [show S (k + 1) = S k + v k from Finset.sum_range_succ v k]
      abel
    rw [hv]
    exact (norm_sub_le _ _).trans (add_le_add (hb k) (hb (k + 1)))
  have hlim : Tendsto S atTop (𝓝 Y) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hmajor.tendsto_atTop_zero
    rw [norm_sub_rev]
    exact hb k
  refine ⟨(hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr hlim, ?_⟩
  -- The cross terms vanish in every finite square, then take the limit.
  have hfinite (k : ℕ) : ‖S k‖ ^ 2 = ∑ i ∈ Finset.range k, ‖v i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, show S k = ∑ i ∈ Finset.range k, v i from rfl,
      sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum, Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · exact fun j _ hj => horth i j hj.symm
    · exact fun h => (h hi).elim
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg ‖v k‖) _).mpr
  exact (hlim.norm.pow 2).congr' (Eventually.of_forall hfinite)


/-- The literal remainder in H, OCYchaos, KH-E41 represents the
difference between the normalized solution and the finite L² sum. -/
theorem remainder_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ)) (γ : InverseTemperature)
    (mn : LevelInterval) (xy : OrderedEndpoints)
    {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ} (I : (k : ℕ) → SdMultipleIntegral P W k)
    (hK : ∀ k, MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure)))
    (hY : MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P) (k : ℕ) :
    ((hY.toLp _ - ∑ i ∈ Finset.range k, γ.1 ^ i • sdChaosTerm P i (I i) mn xy (hK i) :
        Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] sdChaosRemainder P B γ mn xy I hK k := by
  let Y := hY.toLp _
  let v (i : ℕ) := γ.1 ^ i • sdChaosTerm P i (I i) mn xy (hK i)
  filter_upwards [Lp.coeFn_sub Y (∑ i ∈ Finset.range k, v i), hY.coeFn_toLp,
    Lp.coeFn_finsetSum (Finset.range k) v, ae_all_iff.mpr (fun i =>
      Lp.coeFn_smul (γ.1 ^ i) (sdChaosTerm P i (I i) mn xy (hK i)))]
    with ω hsub hy hs hv
  change _ = ySd (fun r => B r ω) γ mn xy -
    ∑ i ∈ Finset.range k, γ.1 ^ i * sdChaosTerm P i (I i) mn xy (hK i) ω
  rw [hsub, Pi.sub_apply, show Y ω = _ from hy, hs, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hv i

/-- The square integral of the literal remainder is the squared error of the
same finite sum in L², as used in H, OCYchaos, KH-E41. -/
theorem integral_remainder_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ)) (γ : InverseTemperature)
    (mn : LevelInterval) (xy : OrderedEndpoints)
    {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ} (I : (k : ℕ) → SdMultipleIntegral P W k)
    (hK : ∀ k, MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure)))
    (hY : MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P) (k : ℕ) :
    Integrable (fun ω => sdChaosRemainder P B γ mn xy I hK k ω ^ 2) P ∧
      (∫ ω, sdChaosRemainder P B γ mn xy I hK k ω ^ 2 ∂P) =
        ‖hY.toLp _ - ∑ i ∈ Finset.range k, γ.1 ^ i • sdChaosTerm P i (I i) mn xy (hK i)‖ ^ 2 := by
  let F := hY.toLp _ - ∑ i ∈ Finset.range k, γ.1 ^ i • sdChaosTerm P i (I i) mn xy (hK i)
  have hf : (fun ω => F ω ^ 2) =ᵐ[P] fun ω => sdChaosRemainder P B γ mn xy I hK k ω ^ 2 :=
    (remainder_ae P B γ mn xy I hK hY k).mono fun ω h => congrArg (fun r : ℝ => r ^ 2) h
  refine ⟨(Lp.memLp F).integrable_sq.congr hf, (integral_congr_ae hf).symm.trans ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  simpa only [← sq] using (real_L2_inner_eq_integral_mul F F).2.symm

private theorem restart_zero_sum {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (γ : InverseTemperature)
    (mn : LevelInterval) (x : ℝ) (T : ℝ≥0) (ω : Ω) :
    (∑ j : Icc mn.1.1 mn.1.2, sdPoissonKernel mn.1.2 j.1 (T : ℝ) 0 *
      ySdForward B γ mn j x 0 ω) = PathLaws.Poisson.q (mn.1.2 - mn.1.1) (T : ℝ) := by
  classical
  let j₀ : Icc mn.1.1 mn.1.2 := ⟨mn.1.1, ⟨le_rfl, mn.2⟩⟩
  have hInit (j : Icc mn.1.1 mn.1.2) :
      ySdForward B γ mn j x 0 ω = if j.1 = mn.1.1 then 1 else 0 := by
    have hxy : (⟨(x, x + ((0 : ℝ≥0) : ℝ)), le_add_of_nonneg_right (NNReal.coe_nonneg 0)⟩ :
        OrderedEndpoints) = ⟨(x, x), le_rfl⟩ := Subtype.ext (Prod.ext rfl (add_zero _))
    unfold ySdForward
    rw [hxy, ySd_initial_impl]
  rw [Finset.sum_eq_single j₀]
  · rw [hInit, ite_eq_left (show j₀.1 = mn.1.1 from rfl), mul_one, sdPoissonKernel, sub_zero]
  · intro j _ hj
    rw [hInit, ite_eq_right (fun h => hj (Subtype.ext h)), mul_zero]
  · exact fun h => (h (Finset.mem_univ j₀)).elim

/-- The finite-chaos error at the next order is one application of the
Yrep stochastic convolution to the current error, as in KH-E41 for H,
OCYchaos. Every row input is in the same predictable L² domain. -/
theorem remainder_succ_ito {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (x : ℝ) (T : ℝ≥0)
    {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ}
    (hrow : ∀ (r : ℤ) (a b : ℝ), a ≤ b →
      W (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a)
    (I : (k : ℕ) → SdMultipleIntegral P W k)
    (hK : ∀ k mn xy, MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure)))
    (k : ℕ) :
    let ℱ := forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1)
    let hF := MildAux.rows_brownian P B hBmeas hB hindep mn x T
    let xy : OrderedEndpoints := ⟨(x, x + (T : ℝ)), le_add_of_nonneg_right T.2⟩
    let ρ := Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
    ∃ f : Icc mn.1.1 mn.1.2 → elementaryIntegralDomain ℱ T P,
      (∀ j, ∀ᵐ u : ℝ≥0 ∂ρ,
        let xy' : OrderedEndpoints := ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩
        let mn' : LevelInterval := ⟨(mn.1.1, j.1), j.2.1⟩
        (fun ω => (f j).1 (u, ω)) =ᵐ[P] fun ω =>
          PathLaws.Poisson.q (mn.1.2 - j.1) ((T : ℝ) - u) *
            sdChaosRemainder P B γ mn' xy' I (fun l => hK l mn' xy') k ω) ∧
      (fun ω => sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) (k + 1) ω) =ᵐ[P]
        ((γ.1 • ∑ j, brownianIntegralL2 hF j ⟨T, mem_Iic.mpr le_rfl⟩ (f j) : Lp ℝ 2 P) : Ω → ℝ) := by
  classical
  let Row := Icc mn.1.1 mn.1.2
  let ℱ := forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1)
  let hF := MildAux.rows_brownian P B hBmeas hB hindep mn x T
  let xy : OrderedEndpoints := ⟨(x, x + (T : ℝ)), le_add_of_nonneg_right T.2⟩
  let ρ := Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
  let a : Iic T := ⟨0, T.2⟩
  let t : Iic T := ⟨T, mem_Iic.mpr le_rfl⟩
  have hat : a ≤ t := T.2
  obtain ⟨hF', hrep⟩ := ySd_restarted_mild_impl P B hBmeas hB hindep γ mn x T
  obtain ⟨Y, J, hspec, hY⟩ := hrep a
  have hhF : hF' = hF := Subsingleton.elim _ _
  subst hF'
  choose F hFint hFsum using fun l =>
    term_succ_ito P B hBmeas hB hindep mn x T hrow l I hK
  let f (j : Row) : elementaryIntegralDomain ℱ T P :=
    Y t j - ∑ l ∈ Finset.range k, γ.1 ^ l • F l j
  have hYsec (j : Row) := Measure.ae_ae_of_ae_prod (hspec t hat j).1
  refine ⟨f, fun j => ?_, ?_⟩
  · -- Subtract the first k integrands of the chaos expansion from the mild input.
    have hfsub := Measure.ae_ae_of_ae_prod
      (Lp.coeFn_sub (Y t j).1 ((∑ l ∈ Finset.range k, γ.1 ^ l • F l j :
        elementaryIntegralDomain ℱ T P) : Lp ℝ 2 (timeProbabilityMeasure T P)))
    have hfadd := Measure.ae_ae_of_ae_prod (Lp.coeFn_finsetSum (Finset.range k)
      (fun l => (γ.1 ^ l • F l j : elementaryIntegralDomain ℱ T P).1))
    have hfall := ae_all_iff.mpr (fun l => Measure.ae_ae_of_ae_prod
      (Lp.coeFn_smul (γ.1 ^ l) (F l j).1))
    filter_upwards [hYsec j, hfsub, hfadd, hfall, ae_all_iff.mpr fun l => hFint l j,
      ae_forwardTime_mem_Ioo T] with u hu hsu hau hsmu hku hT
    filter_upwards [hu, hsu, hau, ae_all_iff.mpr hsmu, ae_all_iff.mpr hku]
      with ω hy hsub hsum hmul hkω
    have hy' : (Y t j).1 (u, ω) =
        PathLaws.Poisson.q (mn.1.2 - j.1) ((T : ℝ) - u) * ySdForward B γ mn j x u ω := by
      simpa only [deterministicKernelInput, sdPoissonKernel, a, t, hT.1, hT.2.le,
        true_and, ite_true] using hy
    change ((Y t j).1 - ((∑ l ∈ Finset.range k, γ.1 ^ l • F l j :
      elementaryIntegralDomain ℱ T P) : Lp ℝ 2 (timeProbabilityMeasure T P))) (u, ω) = _
    rw [hsub, Pi.sub_apply, hy', AddSubmonoid.coe_finsetSum, hsum, Finset.sum_apply]
    simp_rw [Submodule.coe_smul, hmul, Pi.smul_apply, smul_eq_mul, hkω]
    rw [sdChaosRemainder, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · -- Yrep at zero has the same constant term as the order-zero chaos.
    let q := PathLaws.Poisson.q (mn.1.2 - mn.1.1) (T : ℝ)
    let v (l : ℕ) := γ.1 ^ l • sdChaosTerm P l (I l) mn xy (hK l mn xy)
    let S := ∑ j : Row, brownianIntegralL2 hF j t (f j)
    have hS : S = ∑ j : Row, brownianIntegralL2 hF j t (Y t j) -
        ∑ l ∈ Finset.range k, γ.1 ^ l •
          (∑ j : Row, brownianIntegralL2 hF j t (F l j)) := by
      simp only [S, f, map_sub, map_sum, map_smul, Finset.sum_sub_distrib, Finset.smul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range k)]
    have h0 : v 0 = q • Lp.const 2 P (1 : ℝ) := by
      simp only [v, pow_zero, one_smul, term_zero_order, xy, add_sub_cancel_left, q]
    have hsum : (∑ l ∈ Finset.range (k + 1), v l) =
        q • Lp.const 2 P (1 : ℝ) + γ.1 •
          (∑ l ∈ Finset.range k, γ.1 ^ l • ∑ j : Row, brownianIntegralL2 hF j t (F l j)) := by
      rw [Finset.sum_range_succ', h0, add_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show v (l + 1) = γ.1 ^ (l + 1) • sdChaosTerm P (l + 1) (I (l + 1)) mn xy (hK _ _ _) from rfl,
        hFsum l, smul_smul, pow_succ']
    have hYlp := (ySd_l2_bound_impl P B hBmeas hB hindep γ mn xy).1
    have hYeq : hYlp.toLp _ =
        q • Lp.const 2 P (1 : ℝ) + γ.1 • ∑ j : Row, brownianIntegralL2 hF j t (Y t j) := by
      let Jsum := ∑ j : Row, brownianIntegralL2 hF j t (Y t j)
      let g := q • Lp.const 2 P (1 : ℝ)
      apply Lp.ext
      filter_upwards [hYlp.coeFn_toLp, hY, ae_all_iff.mpr (fun j => (hspec t hat j).2),
        Lp.coeFn_add g (γ.1 • Jsum), Lp.coeFn_smul q (Lp.const 2 P (1 : ℝ)),
        Lp.coeFn_const 2 P (1 : ℝ), Lp.coeFn_smul γ.1 Jsum,
        Lp.coeFn_finsetSum Finset.univ (fun j : Row => brownianIntegralL2 hF j t (Y t j))]
        with ω hy hyrep hj hadd hg hconst hγ hJ
      change _ = (g + γ.1 • Jsum) ω
      rw [hy, hadd, Pi.add_apply, hg, Pi.smul_apply, hconst, Function.const_apply,
        smul_eq_mul, mul_one, hγ, Pi.smul_apply, hJ, Finset.sum_apply, smul_eq_mul]
      have h := hyrep.2 t hat
      change ySd (fun r => B r ω) γ mn xy =
        (∑ j : Row, sdPoissonKernel mn.1.2 j.1 (T : ℝ) 0 * ySdForward B γ mn j x 0 ω) +
          γ.1 * ∑ j : Row, J j t ω at h
      rw [restart_zero_sum B γ mn x T ω] at h
      simpa only [hj] using h
    have hR := (remainder_ae P B γ mn xy I (fun l => hK l mn xy) hYlp (k + 1)).symm
    refine hR.trans ?_
    change ((hYlp.toLp _ - ∑ l ∈ Finset.range (k + 1), v l : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      ((γ.1 • S : Lp ℝ 2 P) : Ω → ℝ)
    have hEq : hYlp.toLp _ - ∑ l ∈ Finset.range (k + 1), v l = γ.1 • S := by
      rw [hYeq, hsum, hS, smul_sub]
      abel
    rw [hEq]


private theorem forwardTime_pow (T : ℝ≥0) (k : ℕ) :
    (∫ u : ℝ≥0, (u : ℝ) ^ k ∂Measure.map Real.toNNReal
      (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) =
      (T : ℝ) ^ (k + 1) / (k + 1 : ℝ) := by
  rw [integral_map measurable_real_toNNReal.aemeasurable (by
    exact ((NNReal.continuous_coe.pow k).measurable.aestronglyMeasurable))]
  rw [← restrict_Ioc_eq_restrict_Icc]
  calc
    _ = ∫ s in Ioc (0 : ℝ) (T : ℝ), s ^ k := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [Real.coe_toNNReal s hs.1.le]
    _ = ∫ s in (0 : ℝ)..(T : ℝ), s ^ k :=
      (intervalIntegral.integral_of_le (f := fun s : ℝ => s ^ k)
        (μ := volume) (b := (T : ℝ)) T.2).symm
    _ = _ := by rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private theorem poisson_mem_Icc (d : ℤ) (hd : 0 ≤ d) (L : ℝ) (hL : 0 ≤ L) :
    PathLaws.Poisson.q d L ∈ Icc (0 : ℝ) 1 := by
  rw [PathLaws.Poisson.q_formula d L hd hL, mul_div_assoc]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ Real.exp (-L) * Real.exp L :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ hL _) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Iterating the mild equation from time zero gives the factorial
squared remainder bound in KH-E41 for H, OCYchaos. -/
theorem remainder_sq_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (x : ℝ) (cap : ℝ≥0)
    {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ}
    (hrow : ∀ (r : ℤ) (a b : ℝ), a ≤ b →
      W (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a)
    (I : (k : ℕ) → SdMultipleIntegral P W k)
    (hK : ∀ k mn xy, MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure))) :
    ∀ k (mn : LevelInterval) (T : ℝ≥0), T ≤ cap →
      let xy : OrderedEndpoints := ⟨(x, x + (T : ℝ)), le_add_of_nonneg_right T.2⟩
      Integrable (fun ω => sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2) P ∧
      (∫ ω, sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) k ω ^ 2 ∂P) ≤
        Real.exp (γ.1 ^ 2 * (cap : ℝ)) *
          (γ.1 ^ 2 * ((mn.1.2 - mn.1.1 : ℝ) + 1) * (T : ℝ)) ^ k / (k.factorial : ℝ) := by
  classical
  let M := Real.exp (γ.1 ^ 2 * (cap : ℝ))
  intro k
  induction k with
  | zero =>
    intro mn T hT
    let j : Icc mn.1.1 mn.1.2 := ⟨mn.1.2, ⟨mn.2, le_rfl⟩⟩
    have hh := forward_second_moment_le P B hBmeas hB hindep γ mn x cap j T hT
    have hj : (⟨(mn.1.1, j.1), j.2.1⟩ : LevelInterval) = mn := Subtype.ext rfl
    simp only [ySdForward, hj] at hh
    simpa only [sdChaosRemainder, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one] using hh
  | succ k ih =>
    intro mn T hT
    let Row := Icc mn.1.1 mn.1.2
    let D : ℝ := (mn.1.2 - mn.1.1 : ℝ) + 1
    let A := γ.1 ^ 2 * D
    let xy : OrderedEndpoints := ⟨(x, x + (T : ℝ)), le_add_of_nonneg_right T.2⟩
    let hF := MildAux.rows_brownian P B hBmeas hB hindep mn x T
    let t : Iic T := ⟨T, mem_Iic.mpr le_rfl⟩
    let ρ := Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
    let : IsFiniteMeasure ρ := by dsimp only [ρ]; infer_instance
    let b (u : ℝ≥0) := (M * A ^ k / (k.factorial : ℝ)) * (u : ℝ) ^ k
    have hb (u : ℝ≥0) : 0 ≤ b u := by
      have hD : 0 ≤ D := by
        have hmn : (mn.1.1 : ℝ) ≤ mn.1.2 := Int.cast_le.mpr mn.2
        dsimp only [D]
        linarith only [hmn]
      dsimp only [b, A, M]
      positivity
    have hbInt : Integrable b ρ := by
      have hm : Measurable b := (measurable_const.mul (NNReal.continuous_coe.pow k).measurable)
      have hf : MemLp (fun u : ℝ≥0 => (M * A ^ k / (k.factorial : ℝ)) * (T : ℝ) ^ k) 1 ρ :=
        memLp_const _
      apply memLp_one_iff_integrable.mp
      apply hf.of_le hm.aestronglyMeasurable
      filter_upwards [ae_forwardTime_mem_Ioo T] with u hu
      rw [Real.norm_of_nonneg (hb u), Real.norm_of_nonneg (hb T)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ u.2 (NNReal.coe_le_coe.mpr hu.2.le) k) (by
          have hb' := hb 1
          simpa only [b, NNReal.coe_one, one_pow, mul_one] using hb')
    obtain ⟨f, hf, hR⟩ :=
      remainder_succ_ito P B hBmeas hB hindep γ mn x T hrow I hK k
    let Z := ∑ j : Row, brownianIntegralL2 hF j t (f j)
    have hR₂ : (fun ω => sdChaosRemainder P B γ mn xy I (fun l => hK l mn xy) (k + 1) ω ^ 2)
        =ᵐ[P] fun ω => γ.1 ^ 2 * Z ω ^ 2 := by
      filter_upwards [hR, Lp.coeFn_smul γ.1 Z] with ω hω hs
      change _ = ((γ.1 • Z : Lp ℝ 2 P) : Ω → ℝ) ω at hω
      rw [hω, hs, Pi.smul_apply, smul_eq_mul, mul_pow]
    refine ⟨((Lp.memLp Z).integrable_sq.const_mul _).congr hR₂.symm, ?_⟩
    have hrow_bound (j : Row) :
        ∫ z, (f j).1 z ^ 2 ∂timeProbabilityMeasure T P ≤
          (M * A ^ k / (k.factorial : ℝ)) * ((T : ℝ) ^ (k + 1) / (k + 1 : ℝ)) := by
      have hInt : Integrable (fun z => (f j).1 z ^ 2) (ρ.prod P) := (Lp.memLp (f j).1).integrable_sq
      change (∫ z, (f j).1 z ^ 2 ∂ρ.prod P) ≤ _
      rw [integral_prod _ hInt]
      have hinner : ∀ᵐ u : ℝ≥0 ∂ρ, (∫ ω, (f j).1 (u, ω) ^ 2 ∂P) ≤ b u := by
        filter_upwards [hf j, ae_forwardTime_mem_Ioo T] with u hu huT
        let mn' : LevelInterval := ⟨(mn.1.1, j.1), j.2.1⟩
        let xy' : OrderedEndpoints := ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩
        let q := PathLaws.Poisson.q (mn.1.2 - j.1) ((T : ℝ) - u)
        have hq := poisson_mem_Icc _ (sub_nonneg.mpr j.2.2) _
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huT.2.le))
        have hEq : (∫ ω, (f j).1 (u, ω) ^ 2 ∂P) =
            q ^ 2 * ∫ ω, sdChaosRemainder P B γ mn' xy' I (fun l => hK l mn' xy') k ω ^ 2 ∂P := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [hu] with ω hω
          rw [hω, mul_pow]
        have hnonneg : 0 ≤ ∫ ω, sdChaosRemainder P B γ mn' xy' I (fun l => hK l mn' xy') k ω ^ 2 ∂P :=
          integral_nonneg fun _ => sq_nonneg _
        have hq₂ : q ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hq.1 hq.2 2
        have hmono : (j.1 : ℝ) ≤ mn.1.2 := Int.cast_le.mpr j.2.2
        have hnonneg' : (mn.1.1 : ℝ) ≤ j.1 := Int.cast_le.mpr j.2.1
        have hD₁ : 0 ≤ (j.1 : ℝ) - mn.1.1 + 1 := by linarith only [hnonneg']
        have hD₂ : (j.1 : ℝ) - mn.1.1 + 1 ≤ D := by dsimp only [D]; linarith only [hmono]
        rw [hEq]
        calc
          _ ≤ _ := mul_le_of_le_one_left hnonneg hq₂
          _ ≤ M * (γ.1 ^ 2 * ((j.1 : ℝ) - mn.1.1 + 1) * (u : ℝ)) ^ k / (k.factorial : ℝ) :=
            (ih mn' u (huT.2.le.trans hT)).2
          _ ≤ b u := by
            have hA := mul_le_mul_of_nonneg_left hD₂ (sq_nonneg γ.1)
            have h₀ := mul_nonneg (sq_nonneg γ.1) hD₁
            have hb₀ := mul_nonneg h₀ u.2
            have hle := pow_le_pow_left₀ hb₀ (mul_le_mul_of_nonneg_right hA u.2) k
            dsimp only [b]
            rw [div_mul_eq_mul_div, mul_assoc M, ← mul_pow]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle (show 0 ≤ M from Real.exp_nonneg _))
              (Nat.cast_nonneg k.factorial)
      calc
        _ ≤ ∫ u, b u ∂ρ := integral_mono_ae hInt.integral_prod_left hbInt hinner
        _ = _ := by
          simp only [b, integral_const_mul]
          rw [show (∫ u : ℝ≥0, (u : ℝ) ^ k ∂ρ) = _ from forwardTime_pow T k]
    have hcount : (Fintype.card Row : ℝ) = D := by
      have h := Int.card_fintype_Icc_of_le (a := mn.1.1) (b := mn.1.2) (by have hh := mn.2; omega)
      have hh := congrArg (fun n : ℤ => (n : ℝ)) h
      push_cast at hh
      dsimp only [D]
      linarith only [hh]
    rw [integral_congr_ae hR₂, integral_const_mul]
    have hZ : (∫ ω, Z ω ^ 2 ∂P) = ‖Z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [sq] using (real_L2_inner_eq_integral_mul Z Z).2.symm
    rw [hZ, show ‖Z‖ ^ 2 = _ from norm_sq_sum_row_integrals hF t f]
    calc
      _ ≤ γ.1 ^ 2 * ∑ _j : Row,
          (M * A ^ k / (k.factorial : ℝ)) * ((T : ℝ) ^ (k + 1) / (k + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hrow_bound j) (sq_nonneg _)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcount, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        change γ.1 ^ 2 * (D * _) = M * (A * (T : ℝ)) ^ (k + 1) / _
        rw [pow_succ (A * (T : ℝ)), mul_pow A (T : ℝ), pow_succ (T : ℝ)]
        simp only [div_eq_mul_inv, mul_inv_rev]
        dsimp only [A]
        ring

end KPZHorizon.Picard

end
