module

public import KPZHorizon.Frozen.OCY.Mild.YSd
public import PathLaws.Polymer.SemiDiscrete.Kernel
public import PathLaws.Polymer.SemiDiscrete.Boundary
public import PathLaws.Brownian.TwoSided
public import PathLaws.Poisson.SquaredProduct
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import KPZHorizon.Frozen.OCY.Mild.SdRows
public import KPZHorizon.Frozen.OCY.Mild.YSdForward
public import PathLaws.StochasticIntegral.ForwardWindow
public import PathLaws.Brownian.FeynmanKacRegularity.BrownianAveraging

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws Filter
open PathLaws.Polymer.SemiDiscrete
open scoped BigOperators
open scoped NNReal
open PathLaws.StochasticIntegral

namespace KPZHorizon.MildAux

/-- The initial value in the remark following H, Lemma Yrep follows from the
zero-dimensional integral and the null simplex at coincident endpoints. -/
theorem initial (B : Environment) (γ : InverseTemperature)
    (mn : LevelInterval) (x : ℝ) :
    ySd B γ mn ⟨(x, x), le_rfl⟩ = if mn.1.2 = mn.1.1 then 1 else 0 := by
  -- At equal levels the single Brownian increment is zero.
  by_cases hmn : mn.1.2 = mn.1.1
  · have he : mn = ⟨(mn.1.1, mn.1.1), le_rfl⟩ :=
      Subtype.ext (Prod.ext rfl hmn)
    rw [he]
    simp only [ySd, sub_self, neg_zero, mul_zero, Real.exp_zero,
      one_mul, zSd_same_level_provider, ite_true]
  -- Otherwise the positive-dimensional simplex at equal endpoints is null.
  · have hlt : mn.1.1 < mn.1.2 := lt_of_le_of_ne mn.2 (Ne.symm hmn)
    have hz := zSd_same_endpoint_provider B γ mn.1.1 mn.1.2 hlt x
    simp only [ySd, hz, mul_zero, hmn, ite_false]

/-- The sum of the inclusive-level horizontal lengths is the full length;
H, OCYpart and the Gaussian moment calculation in KH-E37. -/
theorem sum_gaps (d : ℕ) (x y : ℝ) (w : Fin d → ℝ) :
    (∑ i : Fin (d + 1),
      ((Fin.snoc w y : Fin (d + 1) → ℝ) i -
        (Fin.cons x w : Fin (d + 1) → ℝ) i)) = y - x := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ]
  ring

/-- Every horizontal segment in H, OCYpart has nonnegative length. -/
theorem gaps_nonneg (d : ℕ) (x y : ℝ) (hxy : x ≤ y)
    (w : Fin d → ℝ) (hw : w ∈ simplex d x y) (i : Fin (d + 1)) :
    (Fin.cons x w : Fin (d + 1) → ℝ) i ≤
      (Fin.snoc w y : Fin (d + 1) → ℝ) i := by
  cases d with
  | zero => simpa only [Fin.eq_zero, Fin.cons_zero, Fin.snoc_zero] using hxy
  | succ d =>
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero, Fin.snoc_apply_zero] using hw.1.1 0
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa only [Fin.succ_last, Fin.cons_last, Fin.snoc_last] using hw.1.2 (Fin.last d)
      | cast i =>
        rw [Fin.cons_succ, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hw.2 (Fin.castSucc_le_succ i)

/-- Reanchored Brownian increments have the Gaussian exponential moment
used in H, Lemma Yrep, KH-E37. -/
theorem increment_exp_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B P)
    (a b c : ℝ) (hab : a ≤ b) :
    Integrable (fun ω => Real.exp (c * (B ω b - B ω a))) P ∧
      (∫ ω, Real.exp (c * (B ω b - B ω a)) ∂P) =
        Real.exp (c ^ 2 * (b - a) / 2) := by
  have h := ((hB.reanchor_provider a).1.integrable_exp_mul_eval_provider c (b - a))
  simpa only [reanchorPath, ContinuousMap.coe_mk, sub_add_cancel,
    abs_of_nonneg (sub_nonneg.mpr hab)] using h

/-- Independence across the inclusive levels gives the exponential moment
of a fixed polymer path; H, OCYpart and Lemma Yrep, KH-E37. -/
theorem path_exp_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (m : ℤ) (d : ℕ) (x y c : ℝ) (hxy : x ≤ y)
    (w : Fin d → ℝ) (hw : w ∈ simplex d x y) :
    Integrable (fun ω => Real.exp (c * ∑ i : Fin (d + 1),
      (B (m + (i.val : ℤ)) ω ((Fin.snoc w y : Fin (d + 1) → ℝ) i) -
        B (m + (i.val : ℤ)) ω ((Fin.cons x w : Fin (d + 1) → ℝ) i)))) P ∧
    (∫ ω, Real.exp (c * ∑ i : Fin (d + 1),
      (B (m + (i.val : ℤ)) ω ((Fin.snoc w y : Fin (d + 1) → ℝ) i) -
        B (m + (i.val : ℤ)) ω ((Fin.cons x w : Fin (d + 1) → ℝ) i))) ∂P) =
      Real.exp (c ^ 2 * (y - x) / 2) := by
  let X (i : Fin (d + 1)) (ω : Ω) :=
    B (m + (i.val : ℤ)) ω ((Fin.snoc w y : Fin (d + 1) → ℝ) i) -
      B (m + (i.val : ℤ)) ω ((Fin.cons x w : Fin (d + 1) → ℝ) i)
  have hm (i : Fin (d + 1)) : Measurable (X i) :=
    ((ContinuousMap.measurable_eval _).comp (hBmeas _)).sub
      ((ContinuousMap.measurable_eval _).comp (hBmeas _))
  have hi : iIndepFun X P :=
    (iIndepFun.precomp (g := fun i : Fin (d + 1) => m + (i.val : ℤ)) (by
      intro i j hij
      dsimp only at hij
      exact Fin.ext (by omega)) hindep).comp
      (fun i (v : C(ℝ, ℝ)) =>
        v ((Fin.snoc w y : Fin (d + 1) → ℝ) i) -
          v ((Fin.cons x w : Fin (d + 1) → ℝ) i))
      (fun _ => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
  have hmoment i := increment_exp_moment P (B (m + (i.val : ℤ))) (hB _)
    ((Fin.cons x w : Fin (d + 1) → ℝ) i)
    ((Fin.snoc w y : Fin (d + 1) → ℝ) i) c (gaps_nonneg d x y hxy w hw i)
  constructor
  · simpa only [Finset.sum_apply] using
      hi.integrable_exp_mul_sum hm (s := Finset.univ) (fun i _ => (hmoment i).1)
  · have hmgf := hi.mgf_sum hm Finset.univ (t := c)
    simp only [mgf, Finset.sum_apply] at hmgf
    change (∫ ω, Real.exp (c * ∑ i, X i ω) ∂P) = _
    rw [hmgf]
    have hmom : ∀ i : Fin (d + 1), (∫ ω, Real.exp (c * X i ω) ∂P) =
        Real.exp (c ^ 2 * ((Fin.snoc w y : Fin (d + 1) → ℝ) i -
          (Fin.cons x w : Fin (d + 1) → ℝ) i) / 2) := fun i => (hmoment i).2
    simp_rw [hmom]
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_gaps]

/-- The simplex in H, OCYpart has the usual length-to-dimension volume,
including dimension zero and coincident endpoints. -/
theorem simplex_volume (d : ℕ) (x y : ℝ) (hxy : x ≤ y) :
    volume.real (simplex d x y) = (y - x) ^ d / (d.factorial : ℝ) := by
  induction d generalizing x y with
  | zero =>
    have hs : simplex 0 x y = Set.univ := by
      ext w
      simp [simplex, Monotone]
    rw [hs]
    simp [MeasureTheory.measureReal_def, volume_pi, Measure.pi_empty_univ]
  | succ d ih =>
    -- Slice at the first jump, as in the simplex Fubini formula for OCYpart.
    have hfirst := (integral_simplex_first (fun _ => 0) (⟨1, zero_lt_one⟩ : InverseTemperature)
      0 d x y).2.2.2
    simp only [simplexWeight, ContinuousMap.zero_apply, sub_self, Finset.sum_const_zero,
      mul_zero, Real.exp_zero, one_mul, integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at hfirst
    rw [hfirst]
    calc
      _ = ∫ w in Set.Icc x y, (y - w) ^ d / (d.factorial : ℝ) :=
        setIntegral_congr_fun measurableSet_Icc (fun w hw => ih w y hw.2)
      _ = (y - x) ^ (d + 1) / ((d + 1 : ℕ).factorial : ℝ) := by
        rw [integral_div, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hxy,
          intervalIntegral.integral_comp_sub_left (fun w : ℝ => w ^ d), sub_self,
          integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero d), sub_zero, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [div_div, mul_comm (↑d + 1 : ℝ)]

/-- Joint measurability of the polymer weight in its jump coordinates and
environment; H, OCYpart, needed for the Fubini step in Lemma Yrep. -/
theorem measurable_weight {Ω : Type*} [MeasurableSpace Ω]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (γ : InverseTemperature) (m : ℤ) (d : ℕ) (xy : OrderedEndpoints) :
    Measurable (fun z : (Fin d → ℝ) × Ω =>
      simplexWeight (fun r => B r z.2) γ m d xy.1.1 xy.1.2 z.1) := by
  exact (continuous_simplexWeight_joint m d).measurable.comp
    (((Measurable.of_eval fun r => (hBmeas r).comp measurable_snd).prodMk
      (measurable_const.prodMk measurable_const)).prodMk measurable_fst)

/-- The squared fixed-path weight has constant expectation throughout the
ordered simplex; H, Lemma Yrep, KH-E37. -/
theorem path_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (m : ℤ) (d : ℕ) (xy : OrderedEndpoints)
    (w : Fin d → ℝ) (hw : w ∈ simplex d xy.1.1 xy.1.2) :
    Integrable (fun ω => simplexWeight (fun r => B r ω) γ m d xy.1.1 xy.1.2 w ^ 2) P ∧
    (∫ ω, simplexWeight (fun r => B r ω) γ m d xy.1.1 xy.1.2 w ^ 2 ∂P) =
      Real.exp (2 * γ.1 ^ 2 * (xy.1.2 - xy.1.1)) := by
  have h := path_exp_moment P B hBmeas hB hindep m d xy.1.1 xy.1.2
    (2 * γ.1) xy.2 w hw
  have he : (fun ω => simplexWeight (fun r => B r ω) γ m d xy.1.1 xy.1.2 w ^ 2) =
      (fun ω => Real.exp ((2 * γ.1) * ∑ i : Fin (d + 1),
        (B (m + (i.val : ℤ)) ω ((Fin.snoc w xy.1.2 : Fin (d + 1) → ℝ) i) -
          B (m + (i.val : ℤ)) ω ((Fin.cons xy.1.1 w : Fin (d + 1) → ℝ) i)))) := by
    funext ω
    rw [simplexWeight, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  ring

/-- Cauchy--Schwarz on the finite simplex is the constant-path-norm case
of the Minkowski estimate in H, Lemma Yrep, KH-E37. -/
theorem integral_sq_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → ℝ) (hf : Integrable f μ)
    (hf2 : Integrable (fun a => f a ^ 2) μ) (hpos : ∀ a, 0 ≤ f a) :
    (∫ a, f a ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ a, f a ^ 2 ∂μ := by
  have hmem : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hpos) (Eventually.of_forall fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    (by simpa only [ENNReal.ofReal_ofNat] using hmem) (memLp_const (1 : ℝ))
  simp only [mul_one, Real.rpow_two, one_pow, integral_const,
    smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow] at hcs
  have ha : 0 ≤ ∫ a, f a ∂μ := integral_nonneg hpos
  have hb : 0 ≤ ∫ a, f a ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hsq : (∫ a, f a ∂μ) ^ 2 ≤
      (Real.sqrt (∫ a, f a ^ 2 ∂μ) * Real.sqrt (μ.real Set.univ)) ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self ha hcs
  rw [mul_pow, Real.sq_sqrt hb, Real.sq_sqrt (measureReal_nonneg : 0 ≤ μ.real Set.univ)] at hsq
  simpa only [pow_two, mul_comm] using hsq

/-- The Gaussian path moments and the finite-simplex Minkowski bound give
the unnormalized second moment needed in H, Lemma Yrep, KH-E37. -/
theorem partition_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints) :
    MemLp (fun ω => (zSd (fun r => B r ω) γ mn xy).1) 2 P ∧
    Integrable (fun ω => (zSd (fun r => B r ω) γ mn xy).1 ^ 2) P ∧
    (∫ ω, (zSd (fun r => B r ω) γ mn xy).1 ^ 2 ∂P) ≤
      volume.real (simplex (mn.1.2 - mn.1.1).toNat xy.1.1 xy.1.2) ^ 2 *
        Real.exp (2 * γ.1 ^ 2 * (xy.1.2 - xy.1.1)) := by
  let d := (mn.1.2 - mn.1.1).toNat
  let S := simplex d xy.1.1 xy.1.2
  let μ := volume.restrict S
  let W (w : Fin d → ℝ) (ω : Ω) :=
    simplexWeight (fun r => B r ω) γ mn.1.1 d xy.1.1 xy.1.2 w
  have hS : IsCompact S := isCompact_simplex d xy.1.1 xy.1.2
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hS.measure_lt_top⟩
  have hm : Measurable (fun z : (Fin d → ℝ) × Ω => W z.1 z.2) :=
    measurable_weight B hBmeas γ mn.1.1 d xy
  have hmoment : ∀ᵐ w ∂μ,
      Integrable (fun ω => W w ω ^ 2) P ∧
      (∫ ω, W w ω ^ 2 ∂P) = Real.exp (2 * γ.1 ^ 2 * (xy.1.2 - xy.1.1)) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with w hw
    exact path_second_moment P B hBmeas hB hindep γ mn.1.1 d xy w hw
  -- The second moment is constant on the simplex, so product Fubini applies.
  have hW2 : Integrable (fun z : (Fin d → ℝ) × Ω => W z.1 z.2 ^ 2) (μ.prod P) := by
    apply (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨hmoment.mono fun _ h => h.1,
      (integrable_const (Real.exp (2 * γ.1 ^ 2 * (xy.1.2 - xy.1.1)))).congr ?_⟩
    filter_upwards [hmoment] with w hw
    simp only [Real.norm_eq_abs, abs_sq, hw.2]
  have hWmem := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hW2
  have hW := hWmem.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hZ : AEStronglyMeasurable (fun ω => ∫ w, W w ω ∂μ) P :=
    hW.integral_prod_right.aestronglyMeasurable
  have hbound (ω : Ω) : (∫ w, W w ω ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ w, W w ω ^ 2 ∂μ := by
    have hc := continuous_simplexWeight_provider (fun r => B r ω) γ mn.1.1 d xy.1.1 xy.1.2
    exact integral_sq_le μ (fun w => W w ω)
      (hc.continuousOn.integrableOn_compact hS)
      ((hc.pow 2).continuousOn.integrableOn_compact hS) (fun _ => (Real.exp_pos _).le)
  -- This is the constant-integrand-norm case of Minkowski on the simplex.
  have hdom : Integrable (fun ω => μ.real Set.univ * ∫ w, W w ω ^ 2 ∂μ) P :=
    hW2.integral_prod_right.const_mul _
  have hZ2 : Integrable (fun ω => (∫ w, W w ω ∂μ) ^ 2) P :=
    hdom.mono' (hZ.pow 2) (Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs, abs_sq] using hbound ω)
  have hZmem := (memLp_two_iff_integrable_sq hZ).mpr hZ2
  refine ⟨hZmem, hZ2, ?_⟩
  calc
    _ ≤ ∫ ω, μ.real Set.univ * ∫ w, W w ω ^ 2 ∂μ ∂P :=
      integral_mono hZ2 hdom hbound
    _ = μ.real Set.univ * ∫ w, ∫ ω, W w ω ^ 2 ∂P ∂μ := by
      rw [integral_const_mul,
        ← integral_integral_swap (f := fun w ω => W w ω ^ 2) hW2]
    _ = μ.real Set.univ *
        (μ.real Set.univ * Real.exp (2 * γ.1 ^ 2 * (xy.1.2 - xy.1.1))) := by
      rw [integral_congr_ae (hmoment.mono fun _ h => h.2), integral_const, smul_eq_mul]
    _ = _ := by
      rw [measureReal_restrict_apply_univ]
      ring

/-- The finite inclusive row family has the forward Brownian law required
by H, Lemma Yrep, KH-E37. -/
theorem rows_brownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (mn : LevelInterval) (x : ℝ) (T : ℝ≥0) :
    IsBrownianVectorOn
      (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1))
      1 T (fun u ω => forwardBrownianVector (sdRows B mn) x u.1 ω) P := by
  exact forwardWindow_brownian (sdRows B mn) (fun j => hBmeas j.1)
    (fun j => hB j.1)
    (iIndepFun.precomp (g := fun k : Set.Icc mn.1.1 mn.1.2 => k.1)
      Subtype.val_injective hindep) x T

/-- Continuity of the normalized forward kernel in H, Ydef and Lemma Yrep. -/
theorem continuous_forward (B : Environment) (γ : InverseTemperature)
    (mn : LevelInterval) (j : Set.Icc mn.1.1 mn.1.2) (x : ℝ) :
    Continuous (fun u : ℝ≥0 => ySd B γ ⟨(mn.1.1, j.1), j.2.1⟩
      ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩) := by
  let nj : LevelInterval := ⟨(mn.1.1, j.1), j.2.1⟩
  have hxy : Continuous (fun u : ℝ≥0 => (⟨(x, x + (u : ℝ)),
      le_add_of_nonneg_right u.2⟩ : OrderedEndpoints)) :=
    (continuous_const.prodMk (continuous_const.add NNReal.continuous_coe)).subtype_mk _
  have hz : Continuous (fun u : ℝ≥0 =>
      (zSd B γ nj ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩).1) :=
    (continuous_zSd_provider nj).comp
      ((continuous_const (y := B)).prodMk ((continuous_const (y := γ)).prodMk hxy))
  change Continuous (fun u : ℝ≥0 =>
    Real.exp (-(x + (u : ℝ) - x) - γ.1 ^ 2 / 2 * (x + (u : ℝ) - x)) *
      (zSd B γ nj ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩).1)
  apply Continuous.mul ?_ hz
  fun_prop

/-- Every fixed forward kernel is adapted to the increments after its
starting point, as used by H, Lemma Yrep, KH-E37. -/
theorem adapted_forward {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (γ : InverseTemperature) (mn : LevelInterval) (x : ℝ) (T : ℝ≥0)
    (hF : IsBrownianVectorOn
      (forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1))
      1 T (fun u ω => forwardBrownianVector (sdRows B mn) x u.1 ω) P)
    (j : Set.Icc mn.1.1 mn.1.2) (u : Set.Iic T) :
    Measurable[forwardBrownianFiltration (sdRows B mn) x (fun k => hBmeas k.1) u.1]
      (ySdForward B γ mn j x u.1) := by
  let ℱ := forwardBrownianFiltration (sdRows B mn) x (fun k => hBmeas k.1)
  let d := (j.1 - mn.1.1).toNat
  let S := simplex d x (x + (u.1 : ℝ))
  let W (w : S) (ω : Ω) := simplexWeight (fun r => B r ω) γ mn.1.1 d x (x + (u.1 : ℝ)) w.1
  -- Each weight uses only increments at times in the current forward window.
  have heval (k : Set.Icc mn.1.1 mn.1.2) (a : ℝ) (ha : a ∈ Set.Icc x (x + (u.1 : ℝ))) :
      Measurable[ℱ u.1] (fun ω => B k.1 ω a - B k.1 ω x) := by
    let v : Set.Iic T := ⟨⟨a - x, sub_nonneg.mpr ha.1⟩, by
      change a - x ≤ (T : ℝ)
      have hu : (u.1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast u.2
      linarith only [ha.2, hu]⟩
    have hv : v.1 ≤ u.1 := by change a - x ≤ (u.1 : ℝ); linarith only [ha.2]
    have hm := (EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp
      ((hF.adapted v).mono (ℱ.mono hv) le_rfl)
    change Measurable[ℱ u.1] (fun ω => B k.1 ω ((a - x) + x) - B k.1 ω x) at hm
    simpa only [sub_add_cancel] using hm
  have hm (w : S) : Measurable[ℱ u.1] (W w) := by
    apply Measurable.exp
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro i _
    let k : Set.Icc mn.1.1 mn.1.2 := ⟨mn.1.1 + (i.val : ℤ), by
      have hi : (i.val : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hjn := j.2.2
      have hjm := j.2.1
      have hcast : (d : ℤ) = j.1 - mn.1.1 := Int.toNat_of_nonneg (sub_nonneg.mpr hjm)
      constructor <;> omega⟩
    have hl : (Fin.cons x w.1 : Fin (d + 1) → ℝ) i ∈ Set.Icc x (x + (u.1 : ℝ)) := by
      cases i using Fin.cases with
      | zero => exact ⟨le_rfl, le_add_of_nonneg_right u.1.2⟩
      | succ i => exact ⟨w.2.1.1 i, w.2.1.2 i⟩
    have hr : (Fin.snoc w.1 (x + (u.1 : ℝ)) : Fin (d + 1) → ℝ) i ∈
        Set.Icc x (x + (u.1 : ℝ)) := by
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨le_add_of_nonneg_right u.1.2, le_rfl⟩
      | cast i => rw [Fin.snoc_castSucc]; exact ⟨w.2.1.1 i, w.2.1.2 i⟩
    have hi := (heval k _ hr).sub (heval k _ hl)
    convert hi using 1
    funext ω
    dsimp only [k, Pi.sub_apply]
    ring
  -- Joint measurability and subtype integration preserve adaptedness.
  have hcont (ω : Ω) : Continuous (fun w : S => W w ω) :=
    (continuous_simplexWeight_provider (fun r => B r ω) γ mn.1.1 d x _).comp continuous_subtype_val
  have : IsFiniteMeasure (volume.comap (Subtype.val : S → (Fin d → ℝ))) := ⟨by
    rw [comap_subtype_coe_apply (isCompact_simplex d x (x + (u.1 : ℝ))).measurableSet]
    simpa only [Set.image_univ, Subtype.range_coe] using
      (isCompact_simplex d x (x + (u.1 : ℝ))).measure_lt_top⟩
  have hmeas : Measurable[ℱ u.1]
      (fun ω => ∫ w : S, W w ω ∂volume.comap Subtype.val) := by
    let : MeasurableSpace Ω := ℱ u.1
    exact (measurable_uncurry_of_continuous_of_measurable hcont hm).stronglyMeasurable.integral_prod_left.measurable
  have heq : (fun ω => ∫ w : S, W w ω ∂volume.comap Subtype.val) =
      fun ω => (zSd (fun r => B r ω) γ ⟨(mn.1.1, j.1), j.2.1⟩
        ⟨(x, x + (u.1 : ℝ)), le_add_of_nonneg_right u.1.2⟩).1 := by
    funext ω
    exact integral_subtype_comap (μ := volume)
      (isCompact_simplex d x (x + (u.1 : ℝ))).measurableSet
      (simplexWeight (fun r => B r ω) γ mn.1.1 d x (x + (u.1 : ℝ)))
  rw [heq] at hmeas
  exact hmeas.const_mul _

/-- The smooth product test used for the integrating factor in H, Ydif.
The added coordinate carries the ordinary primitive and has zero covariance. -/
theorem exponential_product_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ≥0) (i : ι) (c γ : ℝ) (u : Set.Iic T)
    (z : EuclideanSpace ℝ (Option ι)) :
    let l := Complex.ofRealCLM.comp (γ • EuclideanSpace.proj (𝕜 := ℝ) (some i))
    let E := expLinearC12 T Complex.reCLM c l
    let G := C12Function.ofSpatial T
      (EuclideanSpace.proj (𝕜 := ℝ) (none : Option ι)) (by fun_prop)
    let a : Matrix (Option ι) (Option ι) ℝ :=
      brownianPotentialEmbeddingMatrix * (1 : Matrix ι ι ℝ) * brownianPotentialEmbeddingMatrix.transpose
    E.toFun (u.1 : ℝ) z * G.toFun (u.1 : ℝ) z =
      Real.exp (c * (u.1 : ℝ) + γ * z (some i)) * z none ∧
    (∀ v, E.productGradient G u z v =
      Real.exp (c * (u.1 : ℝ) + γ * z (some i)) *
        (v none + γ * z none * v (some i))) ∧
    E.productGenerator G a u z =
      (c + γ ^ 2 / 2) * Real.exp (c * (u.1 : ℝ) + γ * z (some i)) * z none := by
  classical
  dsimp only
  let l := Complex.ofRealCLM.comp (γ • EuclideanSpace.proj (𝕜 := ℝ) (some i))
  let E := expLinearC12 T Complex.reCLM c l
  let G := C12Function.ofSpatial T
    (EuclideanSpace.proj (𝕜 := ℝ) (none : Option ι)) (by fun_prop)
  let a : Matrix (Option ι) (Option ι) ℝ :=
    brownianPotentialEmbeddingMatrix * (1 : Matrix ι ι ℝ) * brownianPotentialEmbeddingMatrix.transpose
  have he : Complex.exp ((c * (u.1 : ℝ) : ℝ) + l z) =
      (Real.exp (c * (u.1 : ℝ) + γ * z (some i)) : ℂ) := by
    simp only [l, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_apply, PiLp.proj_apply, smul_eq_mul, ← Complex.ofReal_add, Complex.ofReal_exp]
  have hval : E.toFun (u.1 : ℝ) z = Real.exp (c * (u.1 : ℝ) + γ * z (some i)) := by
    change (Complex.exp _).re = _
    rw [he, Complex.ofReal_re]
  have hg (v : EuclideanSpace ℝ (Option ι)) : G.gradient u z v = v none := by
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (none : Option ι)) z v = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  have hgrad (v : EuclideanSpace ℝ (Option ι)) : E.gradient u z v =
      Real.exp (c * (u.1 : ℝ) + γ * z (some i)) * (γ * v (some i)) := by
    rw [expLinearC12_gradient, he]
    simp only [l, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_apply, PiLp.proj_apply, smul_eq_mul, ← Complex.ofReal_mul, Complex.reCLM_apply,
      Complex.ofReal_re]
  have hgg : G.generator a u z = 0 := by
    have hh : fderiv ℝ (fderiv ℝ (G.toFun (u.1 : ℝ))) z = 0 := by
      have hp : fderiv ℝ (G.toFun (u.1 : ℝ)) =
          fun _ => EuclideanSpace.proj (𝕜 := ℝ) (none : Option ι) :=
        funext fun q => (EuclideanSpace.proj (𝕜 := ℝ) (none : Option ι)).fderiv
      rw [hp]
      exact (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.proj (𝕜 := ℝ) (none : Option ι)) z).fderiv
    change 0 + (1 / 2 : ℝ) * ∑ k, ∑ j, a k j *
      (fderiv ℝ (fderiv ℝ (G.toFun (u.1 : ℝ))) z
        (EuclideanSpace.single k 1)) (EuclideanSpace.single j 1) = 0
    simp only [hh, zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hgen : E.generator a u z =
      (c + γ ^ 2 / 2) * Real.exp (c * (u.1 : ℝ) + γ * z (some i)) := by
    have hh := congrArg Complex.re (complexExpLinearC12_generator c l a u z)
    simp only [ComplexC12Function.generator, complexExpLinearC12, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hh
    rw [hh, he]
    simp only [a, brownianPotentialEmbeddingMatrix_covariance]
    simp [l, Matrix.one_apply,
      PiLp.single_apply, eq_comm, mul_comm, ← Complex.ofReal_mul,
      -Complex.ofReal_add, Complex.exp_ofReal_re]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change E.toFun _ z * z none = _
    rw [hval]
  · intro v
    change E.toFun _ z * G.gradient u z v + G.toFun _ z * E.gradient u z v = _
    rw [hval, hg, hgrad]
    change _ + z none * _ = _
    ring
  · change E.toFun _ z * G.generator a u z + G.toFun _ z * E.generator a u z +
      ∑ k, ∑ j, a k j * E.gradient u z (EuclideanSpace.single k 1) *
        G.gradient u z (EuclideanSpace.single j 1) = _
    simp only [hgg, mul_zero, zero_add, hgen, hg]
    have hcross : (∑ k, ∑ j, a k j * E.gradient u z (EuclideanSpace.single k 1) *
        (EuclideanSpace.single j (1 : ℝ)) none) = 0 := by
      simp only [a, brownianPotentialEmbeddingMatrix_covariance]
      simp [PiLp.single_apply]
    rw [hcross, add_zero]
    change z none * _ = _
    ring

/-- The last-level composition identity gives the literal exponential
integrating factor in H, Ydif, on the actual forward time carrier. -/
theorem last_integrating_factor (B : Environment) (γ : InverseTemperature)
    (m n : ℤ) (hmn : m < n) (x : ℝ) (T : ℝ≥0) :
    let H := fun v : ℝ≥0 =>
      Real.exp ((1 + γ.1 ^ 2 / 2) * (v : ℝ) - γ.1 * (B n (x + (v : ℝ)) - B n x)) *
        ySd B γ ⟨(m, n - 1), by omega⟩
          ⟨(x, x + (v : ℝ)), le_add_of_nonneg_right v.2⟩
    Integrable (fun v : Set.Iic T => H v.1) (occupationTimeMeasure T) ∧
    ∀ u : Set.Iic T,
      ySd B γ ⟨(m, n), hmn.le⟩ ⟨(x, x + (u.1 : ℝ)), le_add_of_nonneg_right u.1.2⟩ =
        Real.exp (-(1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) +
          γ.1 * (B n (x + (u.1 : ℝ)) - B n x)) *
          ∫ v in Set.Iic u, H v.1 ∂occupationTimeMeasure T := by
  let nj : LevelInterval := ⟨(m, n - 1), by omega⟩
  let H := fun v : ℝ≥0 =>
    Real.exp ((1 + γ.1 ^ 2 / 2) * (v : ℝ) - γ.1 * (B n (x + (v : ℝ)) - B n x)) *
      ySd B γ nj ⟨(x, x + (v : ℝ)), le_add_of_nonneg_right v.2⟩
  have hY : Continuous (fun v : ℝ≥0 => ySd B γ nj
      ⟨(x, x + (v : ℝ)), le_add_of_nonneg_right v.2⟩) :=
    continuous_forward B γ ⟨(m, n), hmn.le⟩ ⟨n - 1, by
      change m ≤ n - 1 ∧ n - 1 ≤ n
      constructor <;> omega⟩ x
  have hH : Continuous H := by
    apply Continuous.mul ?_ hY
    fun_prop
  have hg : Continuous (fun v : ℝ => H v.toNNReal) := by fun_prop
  have htime := occupationTimeMeasure_setIntegral_eq (T := T) (fun v : ℝ => H v.toNNReal)
    (hg.continuousOn.integrableOn_compact isCompact_Icc)
  refine ⟨by simpa only [Real.toNNReal_coe] using htime.1, ?_⟩
  intro u
  let L := (u.1 : ℝ)
  let C := Real.exp (-L - γ.1 ^ 2 / 2 * L)
  let E := Real.exp (-(1 + γ.1 ^ 2 / 2) * L + γ.1 * (B n (x + L) - B n x))
  have hcomp := (zSd_comp_set B γ m n n hmn le_rfl x (x + L)
    (le_add_of_nonneg_right u.1.2)).2
  have hiic : (Set.Iic u : Set (Set.Iic T)) = Set.Icc ⟨0, T.2⟩ u := by
    ext v
    exact ⟨fun h => ⟨bot_le, h⟩, fun h => h.2⟩
  have hprimitive : (∫ v in Set.Iic u, H v.1 ∂occupationTimeMeasure T) =
      ∫ w in Set.Icc x (x + L), H (w - x).toNNReal := by
    rw [hiic, integral_Icc_eq_integral_Ioc]
    have ht := htime.2 ⟨0, T.2⟩ u (show (0 : ℝ≥0) ≤ u.1 from zero_le)
    simp only [Real.toNNReal_coe, NNReal.coe_zero] at ht
    rw [ht, integral_Icc_eq_integral_Ioc]
    calc
      _ = ∫ w in (0 : ℝ)..L, H w.toNNReal :=
        (intervalIntegral.integral_of_le (show (0 : ℝ) ≤ L from u.1.2)).symm
      _ = ∫ w in x..x + L, H (w - x).toNNReal := by
        simpa only [sub_self, add_sub_cancel_left] using
          (intervalIntegral.integral_comp_sub_right (fun w : ℝ => H w.toNNReal) x
            (a := x) (b := x + L)).symm
      _ = _ := intervalIntegral.integral_of_le (le_add_of_nonneg_right (a := x) u.1.2)
  change Real.exp (-(x + L - x) - γ.1 ^ 2 / 2 * (x + L - x)) *
    (zSd B γ ⟨(m, n), hmn.le⟩ ⟨(x, x + L), le_add_of_nonneg_right u.1.2⟩).1 =
      E * ∫ v in Set.Iic u, H v.1 ∂occupationTimeMeasure T
  simp only [add_sub_cancel_left]
  rw [hcomp, hprimitive, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro w hw
  have hv : ((w - x).toNNReal : ℝ) = w - x := Real.coe_toNNReal _ (sub_nonneg.mpr hw.1)
  have hxw : x + (w - x) = w := by ring
  have hleft : (⟨(min x w, w), min_le_right _ _⟩ : OrderedEndpoints) =
      ⟨(x, w), hw.1⟩ := Subtype.ext (Prod.ext (min_eq_left hw.1) rfl)
  have hright : (⟨(x, x + ((w - x).toNNReal : ℝ)),
      le_add_of_nonneg_right (w - x).toNNReal.2⟩ : OrderedEndpoints) =
      ⟨(x, w), hw.1⟩ := Subtype.ext (Prod.ext rfl (by
        change x + ((w - x).toNNReal : ℝ) = w
        rw [hv, hxw]))
  have hZleft := congrArg (fun xy : OrderedEndpoints => (zSd B γ nj xy).1) hleft
  have hZright := congrArg (fun xy : OrderedEndpoints => (zSd B γ nj xy).1) hright
  simp only [H, ySd, zSd_same_level_provider]
  rw [hZleft, hZright]
  simp only [hv, hxw, min_eq_left hw.2, nj]
  have he : C * Real.exp (γ.1 * (B n (x + L) - B n w)) =
      E * (Real.exp ((1 + γ.1 ^ 2 / 2) * (w - x) - γ.1 * (B n w - B n x)) *
        Real.exp (-(w - x) - γ.1 ^ 2 / 2 * (w - x))) := by
    dsimp only [C, E]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, he]
  ring_nf

end KPZHorizon.MildAux

end
