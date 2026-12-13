module

public import KPZErgodicity.Main.Shape.GreenShortGap
public import KPZErgodicity.Main.Busemann.BrownianStartProofsAux
public import GreensCDRP.GaussianAdapters.HeatKernel
public import PathLaws.Brownian.MaximalTail

/-! Positive logarithmic moments on the Brownian-start unit cell (KE39). -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace KPZErgodicity

private theorem heat_eq_gaussianPDFReal_sub (t x y : ℝ) (ht : 0 < t) :
    GreensCDRP.heat t (x - y) =
      gaussianPDFReal x (NNReal.mk t ht.le) y := by
  calc
    GreensCDRP.heat t (x - y) = GreensCDRP.heat t (y - x) :=
      GreensCDRP.heat_sub_comm t y x
    _ = gaussianPDFReal 0 (NNReal.mk t ht.le) (y - x) :=
      GreensCDRP.heat_eq_centered_gaussianPDFReal ht (y - x)
    _ = gaussianPDFReal x (NNReal.mk t ht.le) y := by
      rw [ProbabilityTheory.gaussianPDFReal_sub y x, zero_add]

/-- A centered Gaussian of variance at most one has uniformly Gaussian tails,
by the scalar Chernoff argument in `measure_tails_le_of_hasLaw_gaussianReal`,
using one fixed tilt uniformly over the variance range. -/
theorem gaussian_unit_variance_tails (v : ℝ≥0) (hv : (v : ℝ) ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) :
    (gaussianReal 0 v).real {y | r ≤ y} ≤ Real.exp (-(r ^ 2) / 2) ∧
    (gaussianReal 0 v).real {y | y ≤ -r} ≤ Real.exp (-(r ^ 2) / 2) := by
  let μ := gaussianReal 0 v
  have hX : HasLaw (fun y : ℝ => y) (gaussianReal 0 v) μ := HasLaw.id
  -- Use the same fixed tilt for all variances in the unit interval.
  have hint (a : ℝ) : Integrable (fun y : ℝ => Real.exp (a * y)) μ := by
    apply mgf_pos_iff.mp
    rw [mgf_gaussianReal hX a]
    exact Real.exp_pos _
  constructor
  · have h := measure_ge_le_exp_mul_mgf r hr (hint r)
    rw [mgf_gaussianReal hX, ← Real.exp_add] at h
    apply h.trans
    apply Real.exp_le_exp.mpr
    have hv0 : 0 ≤ (v : ℝ) := v.coe_nonneg
    nlinarith [sq_nonneg r, mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg r)]
  · have h := measure_le_le_exp_mul_mgf (-r) (neg_nonpos.mpr hr) (hint (-r))
    rw [mgf_gaussianReal hX, ← Real.exp_add] at h
    apply h.trans
    apply Real.exp_le_exp.mpr
    have hv0 : 0 ≤ (v : ℝ) := v.coe_nonneg
    nlinarith [sq_nonneg r, mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg r)]

/-- A shell separated from the unit cell has Gaussian-damped heat mass;
the variance-uniform Chernoff bound is `gaussian_unit_variance_tails` (KE39). -/
theorem heat_shell_mass_le (t x r : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hx : |x| ≤ 1) (hr : 0 ≤ r) (S : Set ℝ)
    (hS : ∀ y ∈ S, r + 1 ≤ |y|) :
    IntegrableOn (fun y => GreensCDRP.heat t (x - y)) S ∧
    (∫ y in S, GreensCDRP.heat t (x - y)) ≤ 2 * Real.exp (-(r ^ 2) / 2) := by
  let v : ℝ≥0 := NNReal.mk t ht.le
  have hv : v ≠ 0 := ne_of_gt (show 0 < v from ht)
  have heq (y : ℝ) : GreensCDRP.heat t (x - y) = gaussianPDFReal x v y := by
    simpa [v] using heat_eq_gaussianPDFReal_sub t x y ht
  have hi : Integrable (fun y => GreensCDRP.heat t (x - y)) := by
    simpa only [heq] using integrable_gaussianPDFReal x v
  refine ⟨hi.integrableOn, ?_⟩
  -- The shell lies in the union of the two centered Gaussian tails.
  let A : Set ℝ := {y | r ≤ y - x ∨ y - x ≤ -r}
  have hsub : S ⊆ A := by
    intro y hy
    have hd := hS y hy
    have hxx := abs_le.mp hx
    rcases (le_abs.mp hd) with hyneg | hypos
    · left; linarith
    · right; linarith
  -- Recenter the shifted Gaussian law to the standard Gaussian before applying both tails.
  have hmap : (gaussianReal x v).real A =
      (gaussianReal 0 v).real {z : ℝ | r ≤ z ∨ z ≤ -r} := by
    have h := congrArg (fun m : Measure ℝ => m.real {z : ℝ | r ≤ z ∨ z ≤ -r})
      (gaussianReal_map_sub_const (μ := x) (v := v) x)
    rw [sub_self] at h
    rw [← h]
    simp only [measureReal_def]
    have hset : MeasurableSet {z : ℝ | r ≤ z ∨ z ≤ -r} :=
      (measurableSet_le measurable_const measurable_id).union
        (measurableSet_le measurable_id measurable_const)
    have hmeas : Measurable (fun y : ℝ => y - x) := measurable_id.sub_const x
    rw [Measure.map_apply hmeas hset]
    rfl
  have htail := gaussian_unit_variance_tails v ht1 r hr
  have hmass : (gaussianReal x v).real A ≤ 2 * Real.exp (-(r ^ 2) / 2) := by
    rw [hmap]
    calc
      _ ≤ (gaussianReal 0 v).real {z : ℝ | r ≤ z} +
          (gaussianReal 0 v).real {z : ℝ | z ≤ -r} := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(r ^ 2) / 2) := by linarith [htail.1, htail.2]
  have hreal : (∫ y in S, GreensCDRP.heat t (x - y)) = (gaussianReal x v).real S := by
    rw [measureReal_def, gaussianReal_apply_eq_integral x hv]
    rw [ENNReal.toReal_ofReal (integral_nonneg (fun y => gaussianPDFReal_nonneg _ _ _))]
    simp only [heq]
  rw [hreal]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hmass

/-- Every subset has heat mass at most one, by the Gaussian density mass
`integral_gaussianPDFReal_eq_one` (KE39). -/
theorem heat_cell_inner_mass_le (t x : ℝ) (ht : 0 < t) (S : Set ℝ) :
    IntegrableOn (fun y => GreensCDRP.heat t (x - y)) S ∧
      (∫ y in S, GreensCDRP.heat t (x - y)) ≤ 1 := by
  let v : ℝ≥0 := NNReal.mk t ht.le
  have hv : v ≠ 0 := ne_of_gt (show 0 < v from ht)
  -- Identify the heat kernel with its translated Gaussian density.
  have heq (y : ℝ) : GreensCDRP.heat t (x - y) = gaussianPDFReal x v y := by
    simpa [v] using heat_eq_gaussianPDFReal_sub t x y ht
  have hi : Integrable (fun y => GreensCDRP.heat t (x - y)) := by
    simpa only [heq] using integrable_gaussianPDFReal x v
  refine ⟨hi.integrableOn, ?_⟩
  -- Restricting the density cannot exceed its total Gaussian mass, which is one.
  calc
    _ ≤ ∫ y : ℝ, GreensCDRP.heat t (x - y) :=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun y => GreensCDRP.HeatKernel.heat_nonneg _ _) hi
    _ = 1 := by simpa only [heq] using integral_gaussianPDFReal_eq_one x hv

/-- A two-sided Brownian path has a measurable exponential envelope on a
compact interval, with the explicit half-path bound from
`PathLaws.brownian_exp_abs_max_moment_provider` (KE39). -/
theorem brownian_compact_exp_envelope (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hB : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM) (R : ℝ≥0) :
    ∃ F : C(ℝ, ℝ) → ℝ, Measurable F ∧ Integrable F BM ∧
      (∀ B, 0 ≤ F B) ∧ (∫ B, F B ∂BM) ≤ 8 * Real.exp ((R : ℝ) / 2) ∧
      ∀ B (y : ℝ), |y| ≤ (R : ℝ) → Real.exp (B y) ≤ F B := by
  let pos (B : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
    ⟨fun u => B u, B.continuous.comp NNReal.continuous_coe⟩
  let neg (B : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
    ⟨fun u => B (-(u : ℝ)), B.continuous.comp NNReal.continuous_coe.neg⟩
  let f (B : C(ℝ, ℝ)) := Real.exp (PathLaws.pathAbsMax R (pos B))
  let g (B : C(ℝ, ℝ)) := Real.exp (PathLaws.pathAbsMax R (neg B))
  -- Apply reflection to both half-path maxima.
  have hf := PathLaws.brownian_exp_abs_max_moment_provider BM pos hB.1 R 1
  have hg := PathLaws.brownian_exp_abs_max_moment_provider BM neg hB.2.1 R 1
  have hfi : Integrable f BM := by simpa only [one_mul] using hf.1
  have hgi : Integrable g BM := by simpa only [one_mul] using hg.1
  have hmpos : Measurable pos := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval (u : ℝ)
  have hmneg : Measurable neg := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval (-(u : ℝ))
  have hmmax : Measurable (PathLaws.pathAbsMax R) :=
    (ContinuousMap.continuous_restrict (Set.Icc 0 R)).norm.measurable
  refine ⟨fun B => f B + g B, ((hmmax.comp hmpos).exp.add ((hmmax.comp hmneg).exp)),
    hfi.add hgi, fun B => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le, ?_, ?_⟩
  · rw [integral_add hfi hgi]
    have h1 : (∫ B, f B ∂BM) ≤ 4 * Real.exp ((R : ℝ) / 2) := by
      simpa only [one_mul, one_pow] using hf.2
    have h2 : (∫ B, g B ∂BM) ≤ 4 * Real.exp ((R : ℝ) / 2) := by
      simpa only [one_mul, one_pow] using hg.2
    linarith
  · -- Select the appropriate half-path and compare with its compact maximum.
    intro B y hy
    let u : ℝ≥0 := ⟨|y|, abs_nonneg y⟩
    have hu : u ≤ R := by exact_mod_cast hy
    by_cases hy0 : 0 ≤ y
    · have hb := (PathLaws.pathAbsMax_le_iff_provider R (pos B) _).1 le_rfl u hu
      change |B (|y|)| ≤ PathLaws.pathAbsMax R (pos B) at hb
      rw [abs_of_nonneg hy0] at hb
      have hyb : B y ≤ PathLaws.pathAbsMax R (pos B) := by
        have := (le_abs_self (B y)).trans hb
        exact this
      exact (Real.exp_le_exp.mpr hyb).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hb := (PathLaws.pathAbsMax_le_iff_provider R (neg B) _).1 le_rfl u hu
      change |B (-|y|)| ≤ PathLaws.pathAbsMax R (neg B) at hb
      rw [abs_of_nonpos (le_of_not_ge hy0), neg_neg] at hb
      have hyb : B y ≤ PathLaws.pathAbsMax R (neg B) := by
        have := (le_abs_self (B y)).trans hb
        exact this
      exact (Real.exp_le_exp.mpr hyb).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

private theorem summable_gaussian_shell_bound (a c : ℝ) (m : ℕ) (hc : 0 ≤ c) :
    Summable (fun n : ℕ => c * ((n : ℝ) + 2) ^ m *
      Real.exp (a * ((n : ℝ) + 2) - ((n : ℝ) - 1)^2 / 2)) := by
  -- Absorb the polynomial into a linear exponential, then compare with a geometric series.
  have hgeom : Summable (fun n : ℕ => (c * m.factorial) * Real.exp (-(n : ℝ))) := by
    simpa only [Nat.cast_ofNat, mul_one] using
      (Real.summable_exp_neg_nat.mul_left (c * m.factorial))
  apply hgeom.of_norm_bounded_eventually_nat
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (16 * (|a + 1| + 1)))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hlarge : max 2 (16 * (|a + 1| + 1)) ≤ (n : ℝ) :=
    hN.trans (by exact_mod_cast hn)
  have hn2 : 2 ≤ (n : ℝ) := (le_max_left _ _).trans hlarge
  have hlin : 16 * (|a + 1| + 1) ≤ (n : ℝ) := (le_max_right _ _).trans hlarge
  have hpow : ((n : ℝ) + 2)^m ≤ m.factorial * Real.exp ((n : ℝ) + 2) := by
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [mul_comm]
    exact (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ (by positivity) m)
  have hexp : ((n : ℝ) + 2) + (a * ((n : ℝ) + 2) - ((n : ℝ) - 1)^2 / 2) ≤ -(n : ℝ) := by
    have H₁ := mul_le_mul_of_nonneg_right (le_abs_self (a + 1))
      (show 0 ≤ (n : ℝ) + 2 by positivity)
    have H₂ := mul_nonneg (abs_nonneg (a + 1)) (show 0 ≤ (n : ℝ) - 2 by linarith)
    have H₃ := mul_nonneg (sub_nonneg.mpr hlin) (show 0 ≤ (n : ℝ) by positivity)
    have H₄ := mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith)
      (show 0 ≤ (3 * (n : ℝ) - 2) by linarith)
    nlinarith only [H₁, H₂, H₃, H₄]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ c * (m.factorial * Real.exp ((n : ℝ) + 2)) *
        Real.exp (a * ((n : ℝ) + 2) - ((n : ℝ) - 1)^2 / 2) := by gcongr
    _ = (c * m.factorial) *
        Real.exp (((n : ℝ) + 2) + (a * ((n : ℝ) + 2) - ((n : ℝ) - 1)^2 / 2)) := by
      rw [Real.exp_add ((n : ℝ) + 2)]
      ac_rfl
    _ ≤ _ := by gcongr

/-- The actual Brownian-start solution has a nonnegative integrable envelope on
the unit cell (KE39), using `greenBoxPowerSup_slab_moments_le` and
`PathLaws.brownian_exp_abs_max_moment_provider`. -/
theorem brownian_start_cell_solution_envelope
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hB : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM)
    (lam : ℝ) (U : (Ω × C(ℝ, ℝ)) → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (U p)) :
    ∃ H : (Ω × C(ℝ, ℝ)) → ℝ, Measurable H ∧ Integrable H (P.prod BM) ∧
      (∀ p, 0 ≤ H p) ∧ ∀ᵐ p ∂P.prod BM, ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ 1 →
        ∀ x : ℝ, |x| ≤ 1 → brownianStartValue 0 (U p) t ht x ≤ H p := by
  classical
  obtain ⟨k, hk, A, hA, hmoment⟩ := greenBoxPowerSup_slab_moments_le P W hW Z hZ
  let R (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 2
  have hR (n : ℕ) : (R n : ℝ) = (n : ℝ) + 2 := by simp [R]
  have hRone (n : ℕ) : 1 < (R n : ℝ) := by rw [hR]; linarith [Nat.cast_nonneg (α := ℝ) n]
  -- Cover the source line with unit shells in the absolute coordinate.
  let S (n : ℕ) : Set ℝ := {y | (n : ℝ) ≤ |y| ∧ |y| ≤ (n : ℝ) + 1}
  let d (n : ℕ) : ℝ := if n = 0 then 1 else 2 * Real.exp (-((n : ℝ) - 1)^2 / 2)
  have hd (n : ℕ) : 0 ≤ d n := by dsimp [d]; split <;> positivity
  have hmass (n : ℕ) (t x : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hx : |x| ≤ 1) :
      IntegrableOn (fun y => GreensCDRP.heat t (x - y)) (S n) ∧
        (∫ y in S n, GreensCDRP.heat t (x - y)) ≤ d n := by
    by_cases hn : n = 0
    · simpa only [d, ite_eq_left hn] using heat_cell_inner_mass_le t x ht (S n)
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have h := heat_shell_mass_le t x ((n : ℝ) - 1) ht ht1 hx (sub_nonneg.mpr hn1)
        (S n) (by intro y hy; rw [sub_add_cancel]; exact hy.1)
      simpa only [d, ite_eq_right hn] using h
  choose F hFm hFi hFn hFe hFb using
    fun n : ℕ => brownian_compact_exp_envelope BM hB (R n)
  -- The normalized Green power controls the first power since k ≥ 1.
  have hshift (ω : Ω) : (Z ω).comp (greenTimeShift 0) = Z ω := by
    ext q
    simp only [ContinuousMap.comp_apply, greenTimeShift, ContinuousMap.coe_mk, add_zero,
      Prod.eta, Subtype.eta]
  let Q (n : ℕ) (ω : Ω) := 1 + greenBoxPowerSup (k : ℝ) 2 (R n) (Z ω)
  have hQm (n : ℕ) : Measurable (Q n) :=
    measurable_const.add ((measurable_greenBoxPowerSup _ _ _).comp hZ.1)
  have hQe (n : ℕ) :
      (∫⁻ ω, Q n ω ∂P) ≤ ENNReal.ofReal ((1 + A.toReal) * (R n : ℝ)^(3*k)) := by
    rw [show Q n = _ by rfl, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have h := (hmoment (R n) (hRone n) 0).1
    simp only [hshift] at h
    have hpow : 1 ≤ (R n : ℝ)^(3*k) := one_le_pow₀ (hRone n).le
    calc
      _ ≤ 1 + A * ENNReal.ofReal ((R n : ℝ)^(3*k)) := add_le_add_right h _
      _ = ENNReal.ofReal (1 + A.toReal * (R n : ℝ)^(3*k)) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA.ne]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [add_mul, one_mul]; linarith)
  have hQb (n : ℕ) (ω : Ω) (t x y : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
      (hx : |x| ≤ 1) (hy : |y| ≤ (R n : ℝ)) :
      ENNReal.ofReal (Z ω (⟨(0, y, t, x), ht⟩, 1)) ≤ Q n ω := by
    let z := ENNReal.ofReal (Z ω (⟨(0, y, t, x), ht⟩, 1))
    let q : ↥(GreensCDRP.timeSpaceBox 2 (R n)) :=
      ⟨(0, y, t, x), ht, ⟨by norm_num, by norm_num⟩,
        ⟨by linarith, by linarith⟩, abs_le.mp hy,
        abs_le.mp (hx.trans (hRone n).le)⟩
    have hz : z ^ k ≤ greenBoxPowerSup (k : ℝ) 2 (R n) (Z ω) := by
      rw [greenBoxPowerSup]
      simpa only [q, z, ENNReal.rpow_natCast] using
        (le_iSup (fun q : ↥(GreensCDRP.timeSpaceBox 2 (R n)) =>
          ENNReal.ofReal (Z ω (⟨q.1, q.2.1⟩, 1)) ^ (k : ℝ)) q)
    by_cases h : z ≤ 1
    · exact h.trans (le_self_add)
    · exact (le_self_pow₀ (le_of_not_ge h) hk.ne').trans (hz.trans le_add_self)
  let D (n : ℕ) := Real.exp (|lam| * (R n : ℝ))
  -- On each shell the deterministic drift costs at most the exponential of its radius.
  have htilt (n : ℕ) (B : C(ℝ, ℝ)) (y : ℝ) (hy : |y| ≤ (R n : ℝ)) :
      Real.exp (B y + lam * y) ≤ D n * F n B := by
    have h := (le_abs_self (lam * y)).trans_eq (abs_mul lam y)
    have he : Real.exp (lam * y) ≤ D n :=
      Real.exp_le_exp.mpr (h.trans (mul_le_mul_of_nonneg_left hy (abs_nonneg lam)))
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul he (hFb n B y hy) (Real.exp_nonneg _) (Real.exp_nonneg _)
  let E (n : ℕ) (p : Ω × C(ℝ, ℝ)) :=
    ENNReal.ofReal (d n * D n) * (Q n p.1 * ENNReal.ofReal (F n p.2))
  have hEm (n : ℕ) : Measurable (E n) :=
    measurable_const.mul (((hQm n).comp measurable_fst).mul
      ((hFm n).comp measurable_snd).ennreal_ofReal)
  -- Tonelli factors each shell expectation into its independent Green and Brownian factors.
  have hEe (n : ℕ) : (∫⁻ p, E n p ∂P.prod BM) ≤ ENNReal.ofReal
      (d n * D n * ((1 + A.toReal) * (R n : ℝ)^(3*k)) *
        (8 * Real.exp ((R n : ℝ) / 2))) := by
    have hb : (∫⁻ B, ENNReal.ofReal (F n B) ∂BM) ≤
        ENNReal.ofReal (8 * Real.exp ((R n : ℝ) / 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hFi n)
        (Filter.Eventually.of_forall (hFn n))]
      exact ENNReal.ofReal_le_ofReal (hFe n)
    dsimp only [E]
    have hm : Measurable (fun p : Ω × C(ℝ, ℝ) => Q n p.1 * ENNReal.ofReal (F n p.2)) :=
      ((hQm n).comp measurable_fst).mul ((hFm n).comp measurable_snd).ennreal_ofReal
    rw [lintegral_const_mul _ hm,
      lintegral_prod_mul (hQm n).aemeasurable (hFm n).ennreal_ofReal.aemeasurable]
    simp only [ENNReal.ofReal_mul (show 0 ≤ d n * D n by exact mul_nonneg (hd n) (Real.exp_nonneg _)),
      ENNReal.ofReal_mul (show 0 ≤ d n * D n * ((1 + A.toReal) * (R n : ℝ)^(3*k)) by
        exact mul_nonneg (mul_nonneg (hd n) (Real.exp_nonneg _)) (by positivity))]
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' (hQe n) hb)
  let Hext (p : Ω × C(ℝ, ℝ)) := ∑' n, E n p
  have hHm : Measurable Hext := Measurable.tsum hEm
  -- Gaussian damping makes the sum of shell expectations finite.
  have hHfin : (∫⁻ p, Hext p ∂P.prod BM) < ∞ := by
    let c : ℝ := 16 * (1 + A.toReal)
    let a : ℝ := |lam| + 1/2
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hbound (n : ℕ) : (∫⁻ p, E n p ∂P.prod BM) ≤ ENNReal.ofReal
        (c * ((n : ℝ) + 2)^(3*k) * Real.exp (a * ((n : ℝ) + 2) - ((n : ℝ)-1)^2/2)) := by
      have hd' : d n ≤ 2 * Real.exp (-((n : ℝ)-1)^2/2) := by
        by_cases hn : n = 0
        · subst n
          simp only [d, ite_eq_left rfl, Nat.cast_zero]
          have hh := Real.add_one_le_exp (-((0 : ℝ) - 1)^2 / 2)
          linarith
        · exact le_of_eq (ite_eq_right hn)
      refine (hEe n).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ (2 * Real.exp (-((n : ℝ)-1)^2/2)) * D n *
            ((1 + A.toReal) * (R n : ℝ)^(3*k)) * (8 * Real.exp ((R n : ℝ)/2)) := by
          have hD : 0 ≤ D n := Real.exp_nonneg _
          gcongr
        _ = _ := by
          dsimp only [D]
          rw [hR]
          dsimp [a, c]
          rw [show (|lam| + 1/2) * ((n : ℝ) + 2) - ((n : ℝ)-1)^2/2 =
            -((n : ℝ)-1)^2/2 + |lam| * ((n : ℝ)+2) + ((n : ℝ)+2)/2 by ring,
            Real.exp_add, Real.exp_add]
          ring
    dsimp only [Hext]
    rw [lintegral_tsum (fun n => (hEm n).aemeasurable)]
    refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_gaussian_shell_bound a c (3*k) hc)]
    exact ENNReal.ofReal_lt_top
  refine ⟨fun p => (Hext p).toReal, hHm.ennreal_toReal,
    integrable_toReal_of_lintegral_ne_top hHm.aemeasurable hHfin.ne,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  -- Pull back the common Green positivity event to the product law.
  have hpos := (Measure.quasiMeasurePreserving_fst (ν := BM)).ae
    (GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ)
  filter_upwards [hU, hpos, ae_lt_top' hHm.aemeasurable hHfin.ne] with p hp hz hfin
  intro t ht ht1 x hx
  apply (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
  by_cases ht0 : t = 0
  · -- The inner shell envelope also controls the actual initial profile.
    subst t
    have hinit : brownianStartValue 0 (U p) 0 ht x = Real.exp (p.2 x + lam * x) := by
      simpa only [brownianStartValue, sub_self, brownianTiltFamily,
        KPZInvariance.initialProfile, ContinuousMap.coe_mk] using hp.1 x
    rw [hinit]
    refine (ENNReal.ofReal_le_ofReal (htilt 0 p.2 x (hx.trans (hRone 0).le))).trans ?_
    refine le_trans ?_ (ENNReal.le_tsum 0)
    have hq : 1 ≤ Q 0 p.1 := le_self_add
    dsimp only [E]
    rw [show d 0 = 1 by rfl, one_mul, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    simpa only [one_mul] using
      mul_le_mul' (le_rfl : ENNReal.ofReal (D 0) ≤ _) (mul_le_mul_left hq (ENNReal.ofReal (F 0 p.2)))
  · -- Decompose the actual Green mixture over the full source line.
    have htp := lt_of_le_of_ne ht (Ne.symm ht0)
    have hs := brownianStartValue_solution (Z p.1) p.2 lam 0 (U p) hp t htp x
    let f (y : ℝ) := GreensCDRP.greenFunction (Z p.1) 1 0 y t x htp *
      Real.exp (p.2 y + lam * y)
    have hfi : Integrable f := hs.2.2.2.1
    have heq : brownianStartValue 0 (U p) t ht x = ∫ y, f y := hs.2.2.2.2.2.2
    have hf (y : ℝ) : 0 ≤ f y := by
      change 0 ≤ (GreensCDRP.heat (t - 0) (x - y) * Z p.1 (⟨(0, y, t, x), ht⟩, 1)) * _
      exact mul_nonneg (mul_nonneg (GreensCDRP.HeatKernel.heat_nonneg _ _)
        (hz 0 y t x 1 ht).le) (Real.exp_nonneg _)
    -- The natural floor gives a covering shell. Subadditivity allows shared boundaries.
    have hcover : (⋃ n, S n) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      exact Set.mem_iUnion.mpr ⟨⌊|y|⌋₊, Nat.floor_le (abs_nonneg y), (Nat.lt_floor_add_one _).le⟩
    rw [heq, ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf)]
    calc
      _ = ∫⁻ y in ⋃ n, S n, ENNReal.ofReal (f y) := by rw [hcover, Measure.restrict_univ]
      _ ≤ ∑' n, ∫⁻ y in S n, ENNReal.ofReal (f y) := lintegral_iUnion_le _ _
      _ ≤ Hext p := ENNReal.tsum_le_tsum fun n => by
        have hm := hmass n t x htp ht1 hx
        have hheatm : Measurable (fun y => ENNReal.ofReal (GreensCDRP.heat t (x - y))) :=
          ((GreensCDRP.HeatKernel.continuous_heat_space t).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
        -- The heat mass on this shell multiplies the two samplewise suprema.
        calc
          _ ≤ ∫⁻ y in S n, ENNReal.ofReal (D n) *
              (Q n p.1 * ENNReal.ofReal (F n p.2)) *
              ENNReal.ofReal (GreensCDRP.heat t (x - y)) := by
            apply lintegral_mono_ae
            have hSm : MeasurableSet (S n) :=
              (measurableSet_le measurable_const measurable_id.abs).inter
                (measurableSet_le measurable_id.abs measurable_const)
            filter_upwards [ae_restrict_mem hSm] with y hy
            have hyR : |y| ≤ (R n : ℝ) := by rw [hR]; have := hy.2; linarith
            change ENNReal.ofReal ((GreensCDRP.heat (t - 0) (x-y) *
              Z p.1 (⟨(0, y, t, x), ht⟩, 1)) * Real.exp (p.2 y + lam*y)) ≤ _
            rw [sub_zero, ENNReal.ofReal_mul (mul_nonneg (GreensCDRP.HeatKernel.heat_nonneg _ _)
              (hz 0 y t x 1 ht).le), ENNReal.ofReal_mul (GreensCDRP.HeatKernel.heat_nonneg _ _)]
            have hb := ENNReal.ofReal_le_ofReal (htilt n p.2 y hyR)
            rw [ENNReal.ofReal_mul (Real.exp_nonneg _)] at hb
            calc
              _ ≤ (ENNReal.ofReal (GreensCDRP.heat t (x-y)) * Q n p.1) *
                  (ENNReal.ofReal (D n) * ENNReal.ofReal (F n p.2)) :=
                mul_le_mul' (mul_le_mul' le_rfl (hQb n p.1 t x y ht ht1 hx hyR)) hb
              _ = _ := by ac_rfl
          _ ≤ E n p := by
            dsimp only [E]
            rw [lintegral_const_mul _ hheatm, ← ofReal_integral_eq_lintegral_ofReal hm.1
              (Filter.Eventually.of_forall fun y => GreensCDRP.HeatKernel.heat_nonneg _ _),
              ENNReal.ofReal_mul (hd n)]
            calc
              _ ≤ ENNReal.ofReal (D n) * (Q n p.1 * ENNReal.ofReal (F n p.2)) *
                  ENNReal.ofReal (d n) :=
                mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hm.2)
              _ = _ := by ac_rfl

/-- The positive logarithm of the actual Brownian-start solution on the
unit cell has a single measurable fourth-moment bound (KE39). -/
theorem brownian_start_cell_positive
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hB : PathLaws.IsTwoSidedBrownianReal (fun B => B) BM)
    (lam : ℝ) (U : (Ω × C(ℝ, ℝ)) → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (U p)) :
    ∃ G : (Ω × C(ℝ, ℝ)) → ℝ, Measurable G ∧ MemLp G 4 (P.prod BM) ∧
      (∀ p, 0 ≤ G p) ∧ ∀ᵐ p ∂P.prod BM, ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ 1 →
        ∀ x : ℝ, |x| ≤ 1 → max 0 (Real.log (brownianStartValue 0 (U p) t ht x)) ≤ G p := by
  obtain ⟨H, hHm, hHi, hHn, hH⟩ := brownian_start_cell_solution_envelope P W hW Z hZ BM hB lam U hU
  let G (p : Ω × C(ℝ, ℝ)) := Real.log (max 1 (H p))
  have hGm : Measurable G := (measurable_const.max hHm).log
  have hGn (p : Ω × C(ℝ, ℝ)) : 0 ≤ G p := Real.log_nonneg (le_max_left _ _)
  refine ⟨G, hGm, ?_, hGn, ?_⟩
  · -- The fourth term of the exponential series bounds the fourth log power.
    apply (integrable_norm_rpow_iff hGm.aestronglyMeasurable (by norm_num) (by simp)).mp
    refine (((integrable_const (1 : ℝ)).add hHi).const_mul 24).mono'
      (by exact (hGm.norm.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [] with p
    have h := (div_le_iff₀ (show (0 : ℝ) < (Nat.factorial 4 : ℝ) by norm_num)).mp
      (Real.pow_div_factorial_le_exp _ (hGn p) 4)
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (hGn p)]
    have hexp : Real.exp (G p) = max 1 (H p) :=
      Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))
    rw [hexp] at h
    norm_num [Nat.factorial] at h
    rw [Real.rpow_ofNat, abs_of_nonneg (pow_nonneg (hGn p) 4)]
    change G p ^ 4 ≤ 24 * (1 + H p)
    rw [mul_comm (24 : ℝ)]
    exact h.trans (mul_le_mul_of_nonneg_right
      (max_le (le_add_of_nonneg_right (hHn p)) (le_add_of_nonneg_left zero_le_one)) (by norm_num))
  · -- Monotonicity of log preserves the common event and all cell endpoints.
    filter_upwards [hH] with p hp
    intro t ht ht1 x hx
    exact max_le (hGn p) (Real.log_le_log ((U p).2 _)
      ((hp t ht ht1 x hx).trans (le_max_right _ _)))

end KPZErgodicity
