module

public import PathLaws.BrownianBridgeGibbs.AssociationAux
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import PathLaws.Brownian.BridgeCovariance
public import PathLaws.Measure.IncreasingPathTestsAux
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Endpoint comparison and covariance facts for the Brownian bridge association argument. -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The endpoint coupling used in the bridge association argument: the same
centred bridge, shifted by ordered affine interpolants, gives ordered paths.
Source: KM-GEN-BRIDGEASSOC, step 3. -/
theorem brownianBridgePath_mono_endpoints {s t : ℝ} (h : s < t)
    {y₁ y₂ x₁ x₂ : ℝ} (hy : y₁ ≤ y₂) (hx : x₁ ≤ x₂)
    (w : C(ℝ≥0, ℝ)) (u : Set.Icc s t) :
    brownianBridgePath h y₁ x₁ w u ≤ brownianBridgePath h y₂ x₂ w u := by
  let r : ℝ := (u.1 - s) / (t - s)
  -- Both coefficients of the endpoint interpolant are nonnegative.
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr u.2.1) (sub_pos.mpr h).le
  have hr₁ : r ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right u.2.2 s)
  have hinterpolant := add_le_add
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hr₁))
    (mul_le_mul_of_nonneg_left hx hr₀)
  -- The Brownian residual is identical for the two bridges.
  change w ⟨u.1 - s, sub_nonneg.mpr u.2.1⟩ -
      r * w ⟨t - s, sub_nonneg.mpr h.le⟩ + y₁ + r * (x₁ - y₁) ≤
    w ⟨u.1 - s, sub_nonneg.mpr u.2.1⟩ -
      r * w ⟨t - s, sub_nonneg.mpr h.le⟩ + y₂ + r * (x₂ - y₂)
  linarith only [hinterpolant]

/-- The covariance kernel in the bridge association argument is nonnegative
throughout the time interval, including its endpoints.
Source: KM-GEN-BRIDGEASSOC, step 2. -/
theorem brownianBridge_covariance_kernel_nonneg {s t : ℝ} (h : s < t)
    (u v : Set.Icc s t) :
    0 ≤ min (u.1 - s) (v.1 - s) - (u.1 - s) * (v.1 - s) / (t - s) := by
  have hT : 0 < t - s := sub_pos.mpr h
  have hu : 0 ≤ u.1 - s := sub_nonneg.mpr u.2.1
  have hv : 0 ≤ v.1 - s := sub_nonneg.mpr v.2.1
  -- In either time order, factor out the earlier elapsed time.
  rcases le_total (u.1 - s) (v.1 - s) with huv | hvu
  · rw [min_eq_left huv]
    have hratio : (v.1 - s) / (t - s) ≤ 1 :=
      (div_le_one hT).mpr (sub_le_sub_right v.2.2 s)
    have hmul := mul_le_mul_of_nonneg_left hratio hu
    rw [← mul_div_assoc, mul_one] at hmul
    exact sub_nonneg.mpr hmul
  · rw [min_eq_right hvu, mul_comm (u.1 - s) (v.1 - s)]
    have hratio : (u.1 - s) / (t - s) ≤ 1 :=
      (div_le_one hT).mpr (sub_le_sub_right u.2.2 s)
    have hmul := mul_le_mul_of_nonneg_left hratio hv
    rw [← mul_div_assoc, mul_one] at hmul
    exact sub_nonneg.mpr hmul

private theorem integrable_grid_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Ω → Fin n → ℝ) (hXm : Measurable X)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ v, |f v| ≤ C) : Integrable (fun ω => f (X ω)) P := by
  obtain ⟨C, hC⟩ := hb
  exact (integrable_const C).mono' (hf.comp hXm).aestronglyMeasurable
    (ae_of_all _ (fun ω => (Real.norm_eq_abs _).symm ▸ hC (X ω)))

private theorem grid_test_mul_bound {α : Type*} {f g : α → ℝ}
    (hf : ∃ C : ℝ, ∀ v, |f v| ≤ C) (hg : ∃ C : ℝ, ∀ v, |g v| ≤ C) :
    ∃ C : ℝ, ∀ v, |f v * g v| ≤ C := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨|C| * |D|, fun v => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hC v).trans (le_abs_self C)) ((hD v).trans (le_abs_self D))
    (abs_nonneg _) (abs_nonneg _)

/-- Finite-dimensional bridge association: a jointly Gaussian vector with the
Brownian bridge covariance at ordered times before the terminal time is associated.
The mean is arbitrary; the proof uses successive Gaussian regression and Harris's inequality.
Source: KM-GEN-BRIDGEASSOC, step 2. -/
theorem integral_mul_ge_mul_integral_gaussian_bridge_grid
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (T : ℝ) (hT : 0 < T) (τ : Fin n → ℝ) (hτ : StrictMono τ)
    (hτ₀ : ∀ i, 0 ≤ τ i) (hτT : ∀ i, τ i < T)
    (X : Ω → Fin n → ℝ) (hXm : Measurable X) (hX : HasGaussianLaw X P)
    (hcov : ∀ i j, cov[fun ω => X ω i, fun ω => X ω j; P] =
      min (τ i) (τ j) - τ i * τ j / T)
    (f g : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfmono : Monotone f) (hgmono : Monotone g)
    (hfbound : ∃ C : ℝ, ∀ v, |f v| ≤ C)
    (hgbound : ∃ C : ℝ, ∀ v, |g v| ≤ C) :
    Integrable (fun ω => f (X ω)) P ∧ Integrable (fun ω => g (X ω)) P ∧
      Integrable (fun ω => f (X ω) * g (X ω)) P ∧
      (∫ ω, f (X ω) ∂P) * (∫ ω, g (X ω) ∂P) ≤ ∫ ω, f (X ω) * g (X ω) ∂P := by
  refine ⟨integrable_grid_test P X hXm f hf hfbound,
    integrable_grid_test P X hXm g hg hgbound,
    integrable_grid_test P X hXm (fun v => f v * g v) (hf.mul hg)
      (grid_test_mul_bound hfbound hgbound), ?_⟩
  induction n generalizing T with
  | zero =>
    -- A vector with no coordinates is constant.
    have hc (ω : Ω) : X ω = Fin.elim0 := Subsingleton.elim _ _
    have hIf := integral_eq_const (μ := P) (ae_of_all P (fun ω => congrArg f (hc ω)))
    have hIg := integral_eq_const (μ := P) (ae_of_all P (fun ω => congrArg g (hc ω)))
    have hIfg := integral_eq_const (μ := P)
      (ae_of_all P (fun ω => congrArg (fun v => f v * g v) (hc ω)))
    rw [hIf, hIg, hIfg]
  | succ n ih =>
    let c : Fin n → ℝ := fun i => (T - τ i.succ) / (T - τ 0)
    let A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ -
        c i • ContinuousLinearMap.proj 0
    let Y : Ω → Fin n → ℝ := fun ω i => X ω i.succ - c i * X ω 0
    have hY : HasGaussianLaw Y P := hX.map_fun A
    have hYm : Measurable Y := A.continuous.measurable.comp hXm
    have hLp (i : Fin (n + 1)) := (hX.eval i).memLp_two
    have hd : 0 < T - τ 0 := sub_pos.mpr (hτT 0)
    have h0i (i : Fin n) : τ 0 ≤ τ i.succ := hτ.monotone (Fin.zero_le _)
    have hc₀ (i : Fin n) : 0 ≤ c i := div_nonneg (sub_pos.mpr (hτT _)).le hd.le
    -- The residual vector is independent of the first Gaussian coordinate.
    have hcross (i : Fin n) : cov[fun ω => X ω 0, fun ω => Y ω i; P] = 0 := by
      change cov[fun ω => X ω 0, fun ω => X ω i.succ - c i * X ω 0; P] = 0
      rw [covariance_fun_sub_right (hLp 0) (hLp i.succ) ((hLp 0).const_mul _),
        covariance_const_mul_right, hcov, hcov, min_eq_left (h0i i), min_self]
      dsimp only [c]
      field_simp
      ring
    let L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0
    have hjoint : HasGaussianLaw (fun ω => ((fun _ : Fin 1 => X ω 0), Y ω)) P :=
      hX.map_fun (L.prod A)
    have hind : IndepFun (fun ω => X ω 0) Y P :=
      (hjoint.indepFun_of_covariance_eval (fun _ i => hcross i)).comp
        (show Measurable (fun v : Fin 1 → ℝ => v 0) from by fun_prop) measurable_id
    -- Regression leaves a bridge covariance on the remaining shorter interval.
    have hYcov (i j : Fin n) : cov[fun ω => Y ω i, fun ω => Y ω j; P] =
        min (τ i.succ - τ 0) (τ j.succ - τ 0) -
          (τ i.succ - τ 0) * (τ j.succ - τ 0) / (T - τ 0) := by
      change cov[fun ω => X ω i.succ - c i * X ω 0,
        fun ω => X ω j.succ - c j * X ω 0; P] = _
      rw [covariance_fun_sub_fun_sub (hLp i.succ) ((hLp 0).const_mul _)
        (hLp j.succ) ((hLp 0).const_mul _), covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_right,
        hcov, hcov, hcov, hcov, min_eq_right (h0i i), min_eq_left (h0i j), min_self,
        min_sub_sub_right]
      dsimp only [c]
      rcases le_total (τ i.succ) (τ j.succ) with hij | hji
      · rw [min_eq_left hij]
        field_simp
        ring
      · rw [min_eq_right hji]
        field_simp
        ring
    let μ := P.map (fun ω => X ω 0)
    let ν := P.map Y
    have hX₀m : Measurable (fun ω => X ω 0) := (measurable_pi_apply 0).comp hXm
    have hν : ∀ q r : (Fin n → ℝ) → ℝ, Measurable q → Measurable r →
        Monotone q → Monotone r → (∃ C : ℝ, ∀ v, |q v| ≤ C) →
        (∃ C : ℝ, ∀ v, |r v| ≤ C) →
        Integrable q ν ∧ Integrable r ν ∧ Integrable (fun v => q v * r v) ν ∧
          (∫ v, q v ∂ν) * (∫ v, r v ∂ν) ≤ ∫ v, q v * r v ∂ν := by
      intro q r hq hr hqm hrm hqb hrb
      refine ⟨integrable_grid_test ν id measurable_id q hq hqb,
        integrable_grid_test ν id measurable_id r hr hrb,
        integrable_grid_test ν id measurable_id (fun v => q v * r v) (hq.mul hr)
          (grid_test_mul_bound hqb hrb), ?_⟩
      rw [integral_map hYm.aemeasurable hq.aestronglyMeasurable,
        integral_map hYm.aemeasurable hr.aestronglyMeasurable,
        integral_map (f := fun v => q v * r v) hYm.aemeasurable
          (hq.mul hr).aestronglyMeasurable]
      exact ih (T - τ 0) hd (fun i => τ i.succ - τ 0)
        (fun i j hij => sub_lt_sub_right (hτ (Fin.succ_lt_succ_iff.mpr hij)) _)
        (fun i => sub_nonneg.mpr (h0i i))
        (fun i => sub_lt_sub_right (hτT _) _) Y hYm hY hYcov q r hq hr hqm hrm hqb hrb
    -- Reconstruction is increasing because every regression coefficient is nonnegative.
    let Φ : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun p =>
      Fin.cons p.1 (fun i => p.2 i + c i * p.1)
    have hΦm : Measurable Φ := by
      apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_fst
      · exact ((measurable_pi_apply j).comp measurable_snd).add
          (measurable_const.mul measurable_fst)
    have hΦmono : Monotone Φ := by
      intro p q hpq
      apply Fin.cons_le_cons.mpr
      exact ⟨hpq.1, fun i => add_le_add (hpq.2 i)
        (mul_le_mul_of_nonneg_left hpq.1 (hc₀ i))⟩
    have hΦX (ω : Ω) : Φ (X ω 0, Y ω) = X ω := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change X ω j.succ - c j * X ω 0 + c j * X ω 0 = X ω j.succ
        ring
    have hmap : P.map (fun ω => (X ω 0, Y ω)) = μ.prod ν :=
      hind.map_prod_eq_prod_map_map hX₀m.aemeasurable hYm.aemeasurable
    have htransport (q : (Fin (n + 1) → ℝ) → ℝ) (hq : Measurable q) :
        (∫ p, q (Φ p) ∂μ.prod ν) = ∫ ω, q (X ω) ∂P := by
      rw [← hmap, integral_map (f := fun p => q (Φ p)) (hX₀m.prodMk hYm).aemeasurable
        (hq.comp hΦm).aestronglyMeasurable]
      simp only [hΦX]
    have hresult := integral_mul_ge_mul_integral_prod μ ν hν
      (fun p => f (Φ p)) (fun p => g (Φ p)) (hf.comp hΦm) (hg.comp hΦm)
      (hfmono.comp hΦmono) (hgmono.comp hΦmono)
      ⟨hfbound.choose, fun p => hfbound.choose_spec _⟩
      ⟨hgbound.choose, fun p => hgbound.choose_spec _⟩
    have hineq := hresult.2.2.2
    rw [htransport f hf, htransport g hg,
      htransport (fun v => f v * g v) (hf.mul hg)] at hineq
    exact hineq

/-- Finite-evaluation association under the free Brownian bridge law: bounded
measurable increasing tests on an ordered interior grid are positively correlated.
This is the finite-dimensional step of the bridge Harris inequality.
Source: KM-GEN-BRIDGEASSOC, step 2. -/
theorem integral_mul_ge_mul_integral_brownianBridgeLaw_grid
    {s t : ℝ} (h : s < t) (y x : ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (n : ℕ) (τ : Fin n → Set.Ioo s t) (hτ : StrictMono τ)
    (f g : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfmono : Monotone f) (hgmono : Monotone g)
    (hfbound : ∃ C : ℝ, ∀ v, |f v| ≤ C)
    (hgbound : ∃ C : ℝ, ∀ v, |g v| ≤ C) :
    let Q := (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ))
    let E := fun p : C(Set.Icc s t, ℝ) =>
      fun i => p ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩
    Integrable (fun p => f (E p)) Q ∧ Integrable (fun p => g (E p)) Q ∧
      Integrable (fun p => f (E p) * g (E p)) Q ∧
      (∫ p, f (E p) ∂Q) * (∫ p, g (E p) ∂Q) ≤ ∫ p, f (E p) * g (E p) ∂Q := by
  let E := fun p : C(Set.Icc s t, ℝ) =>
    fun i => p ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩
  have hEm : Measurable E := by
    apply Measurable.of_eval
    intro i
    exact ContinuousMap.measurable_eval _
  let B := brownianBridgePath h y x
  have hBm : Measurable B := measurable_brownianBridgePath h y x
  have hXm : Measurable (fun w => E (B w)) := hEm.comp hBm
  have hbridge := hasGaussianLaw_brownianBridgePath_eval h y x
    (W : Measure C(ℝ≥0, ℝ)) hW.toIsPreBrownianReal
    (fun i : Fin n => (⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩ : Set.Icc s t))
  have hresult := integral_mul_ge_mul_integral_gaussian_bridge_grid
    (W : Measure C(ℝ≥0, ℝ)) n (t - s) (sub_pos.mpr h)
    (fun i => (τ i).1 - s)
    (fun i j hij => sub_lt_sub_right (show (τ i).1 < (τ j).1 from hτ hij) s)
    (fun i => sub_nonneg.mpr (τ i).2.1.le)
    (fun i => sub_lt_sub_right (τ i).2.2 s)
    (fun w => E (B w)) hXm hbridge.1 hbridge.2.2
    f g hf hg hfmono hgmono hfbound hgbound
  have hfi : Integrable (fun p => f (E p))
      (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ)) := by
    change Integrable (fun p => f (E p)) ((W : Measure C(ℝ≥0, ℝ)).map B)
    exact (integrable_map_measure (hf.comp hEm).aestronglyMeasurable hBm.aemeasurable).mpr
      hresult.1
  have hgi : Integrable (fun p => g (E p))
      (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ)) := by
    change Integrable (fun p => g (E p)) ((W : Measure C(ℝ≥0, ℝ)).map B)
    exact (integrable_map_measure (hg.comp hEm).aestronglyMeasurable hBm.aemeasurable).mpr
      hresult.2.1
  have hfgi : Integrable (fun p => f (E p) * g (E p))
      (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ)) := by
    change Integrable (fun p => f (E p) * g (E p)) ((W : Measure C(ℝ≥0, ℝ)).map B)
    exact (integrable_map_measure ((hf.comp hEm).mul (hg.comp hEm)).aestronglyMeasurable
      hBm.aemeasurable).mpr hresult.2.2.1
  refine ⟨hfi, hgi, hfgi, ?_⟩
  change (∫ p, f (E p) ∂(W : Measure C(ℝ≥0, ℝ)).map B) *
    (∫ p, g (E p) ∂(W : Measure C(ℝ≥0, ℝ)).map B) ≤
    ∫ p, f (E p) * g (E p) ∂(W : Measure C(ℝ≥0, ℝ)).map B
  rw [integral_map (f := fun p => f (E p)) hBm.aemeasurable
      (hf.comp hEm).aestronglyMeasurable,
    integral_map (f := fun p => g (E p)) hBm.aemeasurable
      (hg.comp hEm).aestronglyMeasurable,
    integral_map (f := fun p => f (E p) * g (E p)) hBm.aemeasurable
      ((hf.comp hEm).mul (hg.comp hEm)).aestronglyMeasurable]
  exact hresult.2.2.2

/-- Bounded continuous increasing path tests under the Brownian bridge law are
positively correlated. This is the continuous-test limit in the bridge Harris argument,
obtained by order preserving interpolation of increasingly fine interior grids.
Source: KM-GEN-BRIDGEASSOC, step 3. -/
theorem integral_mul_ge_mul_integral_brownianBridgeLaw_continuous
    {s t : ℝ} (h : s < t) (y x : ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (F G : C(C(Set.Icc s t, ℝ), ℝ))
    (hFmono : ∀ X Y : C(Set.Icc s t, ℝ), (∀ u, X u ≤ Y u) → F X ≤ F Y)
    (hGmono : ∀ X Y : C(Set.Icc s t, ℝ), (∀ u, X u ≤ Y u) → G X ≤ G Y)
    (hFbound : ∃ C : ℝ, ∀ X, |F X| ≤ C)
    (hGbound : ∃ C : ℝ, ∀ X, |G X| ≤ C) :
    let Q := (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ))
    Integrable F Q ∧ Integrable G Q ∧ Integrable (fun X => F X * G X) Q ∧
      (∫ X, F X ∂Q) * (∫ X, G X ∂Q) ≤ ∫ X, F X * G X ∂Q := by
  classical
  let Q := (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ))
  -- Continuous interpolation on finer interior grids converges in the uniform norm.
  choose k τ L hτ hL hLmono happrox using
    (fun n : ℕ => exists_interior_grid_interpolation h ((2⁻¹ : ℝ) ^ n)
      (pow_pos (by norm_num) n))
  let grid := fun (n : ℕ) (X : C(Set.Icc s t, ℝ)) (i : Fin (k n)) =>
    X ⟨(τ n i).1, (τ n i).2.1.le, (τ n i).2.2.le⟩
  have hscale : Filter.Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpath (X : C(Set.Icc s t, ℝ)) :
      Filter.Tendsto (fun n => L n (grid n X)) Filter.atTop (nhds X) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous X.continuous) (ε / 2) (half_pos hε)
    filter_upwards [hscale.eventually (gt_mem_nhds hδ)] with n hn
    have herror : dist (L n (grid n X)) X ≤ ε / 2 :=
      happrox n X (ε / 2) (half_pos hε).le (fun u v huv =>
        (hmod (huv.trans_lt hn)).le)
    exact herror.trans_lt (half_lt_self hε)
  have hgridm (n : ℕ) : Measurable (grid n) := by
    apply Measurable.of_eval
    intro i
    exact ContinuousMap.measurable_eval _
  -- Boundedness proves integrability and supplies a single dominating function.
  have hint (H : C(C(Set.Icc s t, ℝ), ℝ))
      (hb : ∃ C : ℝ, ∀ X, |H X| ≤ C) : Integrable H Q := by
    obtain ⟨C, hC⟩ := hb
    exact (integrable_const C).mono' H.continuous.measurable.aestronglyMeasurable
      (ae_of_all Q (fun X => (Real.norm_eq_abs _).symm ▸ hC X))
  have hconv (H : C(C(Set.Icc s t, ℝ), ℝ))
      (hb : ∃ C : ℝ, ∀ X, |H X| ≤ C) :
      Filter.Tendsto (fun n => ∫ X, H (L n (grid n X)) ∂Q) Filter.atTop
        (nhds (∫ X, H X ∂Q)) := by
    obtain ⟨C, hC⟩ := hb
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (H.continuous.measurable.comp
        ((hL n).measurable.comp (hgridm n))).aestronglyMeasurable)
      (integrable_const C)
      (fun n => ae_of_all Q (fun X => (Real.norm_eq_abs _).symm ▸ hC _))
      (ae_of_all Q (fun X => H.continuous.continuousAt.tendsto.comp (hpath X)))
  have hFGbound : ∃ C : ℝ, ∀ X, |(F * G) X| ≤ C :=
    grid_test_mul_bound hFbound hGbound
  refine ⟨hint F hFbound, hint G hGbound, hint (F * G) hFGbound, ?_⟩
  -- Apply finite-grid association to the interpolated increasing tests.
  have horder (n : ℕ) :
      (∫ X, F (L n (grid n X)) ∂Q) * (∫ X, G (L n (grid n X)) ∂Q) ≤
        ∫ X, (F * G) (L n (grid n X)) ∂Q := by
    exact (integral_mul_ge_mul_integral_brownianBridgeLaw_grid h y x W hW
      (k n) (τ n) (hτ n) (fun v => F (L n v)) (fun v => G (L n v))
      (F.continuous.comp (hL n)).measurable (G.continuous.comp (hL n)).measurable
      (fun v w hvw => hFmono _ _ (hLmono n v w hvw))
      (fun v w hvw => hGmono _ _ (hLmono n v w hvw))
      ⟨hFbound.choose, fun v => hFbound.choose_spec _⟩
      ⟨hGbound.choose, fun v => hGbound.choose_spec _⟩).2.2.2
  -- Dominated convergence passes the product and both expectations to the limit.
  exact le_of_tendsto_of_tendsto ((hconv F hFbound).mul (hconv G hGbound))
    (hconv (F * G) hFGbound) (Filter.Eventually.of_forall horder)

/-- The Brownian bridge Harris inequality: bounded measurable increasing path
tests are positively correlated. Finite-grid association passes to continuous
tests by interpolation and to Borel tests by the increasing-test extension theorem.
Source: KM-GEN-BRIDGEASSOC, step 3, with the existing Borel-test extension. -/
theorem integral_mul_ge_mul_integral_brownianBridgeLaw
    {s t : ℝ} (h : s < t) (y x : ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (F G : C(Set.Icc s t, ℝ) → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFmono : ∀ X Y : C(Set.Icc s t, ℝ), (∀ u, X u ≤ Y u) → F X ≤ F Y)
    (hGmono : ∀ X Y : C(Set.Icc s t, ℝ), (∀ u, X u ≤ Y u) → G X ≤ G Y)
    (hFbound : ∃ C : ℝ, ∀ X, |F X| ≤ C)
    (hGbound : ∃ C : ℝ, ∀ X, |G X| ≤ C) :
    let Q := (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ))
    Integrable F Q ∧ Integrable G Q ∧ Integrable (fun X => F X * G X) Q ∧
      (∫ X, F X ∂Q) * (∫ X, G X ∂Q) ≤ ∫ X, F X * G X ∂Q := by
  -- First extend the second argument while the first argument is continuous.
  have hmixed (q : C(C(Set.Icc s t, ℝ), ℝ))
      (hqb : ∃ C : ℝ, ∀ X, |q X| ≤ C)
      (hqm : ∀ X Y : C(Set.Icc s t, ℝ), (∀ u, X u ≤ Y u) → q X ≤ q Y) :
      Integrable q (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ)) ∧
      Integrable F (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ)) ∧
      Integrable (fun X => q X * F X)
        (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ)) ∧
      (∫ X, q X ∂brownianBridgeLaw h y x W) * (∫ X, F X ∂brownianBridgeLaw h y x W) ≤
        ∫ X, q X * F X ∂brownianBridgeLaw h y x W := by
    exact integral_mul_ge_mul_integral_borel_path_of_continuous_right
      (brownianBridgeLaw h y x W) q q.continuous.measurable hqb
      (fun r hrb hrm =>
        integral_mul_ge_mul_integral_brownianBridgeLaw_continuous h y x W hW
          q r hqm hrm hqb hrb)
      F hF hFbound hFmono
  -- Symmetry gives the continuous tests needed to extend the other argument.
  exact integral_mul_ge_mul_integral_borel_path_of_continuous_right
    (brownianBridgeLaw h y x W) F hF hFbound
    (fun q hqb hqm => by
      have hh := hmixed q hqb hqm
      refine ⟨hh.2.1, hh.1, ?_, ?_⟩
      · simpa only [mul_comm] using hh.2.2.1
      · simpa only [mul_comm] using hh.2.2.2)
    G hG hGbound hGmono

/-- Finite-evaluation Brownian bridge association holds for any time list,
including repetitions and endpoints, by composing measurable increasing tests
with the path evaluations in the bridge Harris inequality.
Source: KM-GEN-BRIDGEASSOC, finite-evaluation goal. -/
theorem integral_mul_ge_mul_integral_brownianBridgeLaw_eval
    {s t : ℝ} (h : s < t) (y x : ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (n : ℕ) (τ : Fin n → Set.Icc s t)
    (f g : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfmono : Monotone f) (hgmono : Monotone g)
    (hfbound : ∃ C : ℝ, ∀ v, |f v| ≤ C)
    (hgbound : ∃ C : ℝ, ∀ v, |g v| ≤ C) :
    let Q := (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ))
    let E := fun p : C(Set.Icc s t, ℝ) => fun i => p (τ i)
    Integrable (fun p => f (E p)) Q ∧ Integrable (fun p => g (E p)) Q ∧
      Integrable (fun p => f (E p) * g (E p)) Q ∧
      (∫ p, f (E p) ∂Q) * (∫ p, g (E p) ∂Q) ≤ ∫ p, f (E p) * g (E p) ∂Q := by
  have hE : Measurable (fun p : C(Set.Icc s t, ℝ) => fun i => p (τ i)) :=
    .of_eval (fun i => ContinuousMap.measurable_eval (τ i))
  exact integral_mul_ge_mul_integral_brownianBridgeLaw h y x W hW
    (fun p => f (fun i => p (τ i))) (fun p => g (fun i => p (τ i)))
    (hf.comp hE) (hg.comp hE)
    (fun X Y hXY => hfmono (fun i => hXY (τ i)))
    (fun X Y hXY => hgmono (fun i => hXY (τ i)))
    ⟨hfbound.choose, fun X => hfbound.choose_spec _⟩
    ⟨hgbound.choose, fun X => hgbound.choose_spec _⟩

/-- The domination consequence of the bridge Harris inequality: a bounded
positive increasing tilt and a measurable decreasing event are negatively correlated.
Source: KM-GEN-BRIDGEASSOC, step 4. -/
theorem integral_tilt_indicator_le_brownianBridgeLaw
    {s t : ℝ} (h : s < t) (y x : ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (w : C(Set.Icc s t, ℝ) → ℝ) (hwm : Measurable w) (hwpos : ∀ X, 0 < w X)
    (hwmono : ∀ X Y : C(Set.Icc s t, ℝ), (∀ u, X u ≤ Y u) → w X ≤ w Y)
    (hwbound : ∃ C : ℝ, ∀ X, |w X| ≤ C)
    (A : Set C(Set.Icc s t, ℝ)) (hA : MeasurableSet A) (hAlower : IsLowerSet A) :
    let Q := (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ))
    Integrable w Q ∧ Integrable (fun X => w X * A.indicator (fun _ => (1 : ℝ)) X) Q ∧
      0 < (∫ X, w X ∂Q) ∧
      (∫ X, w X * A.indicator (fun _ => (1 : ℝ)) X ∂Q) ≤
        (∫ X, w X ∂Q) * Q.real A := by
  classical
  let Q := (brownianBridgeLaw h y x W : Measure C(Set.Icc s t, ℝ))
  let a : C(Set.Icc s t, ℝ) → ℝ := A.indicator (fun _ => 1)
  have ham : Measurable a := measurable_const.indicator hA
  have hab (X) : |a X| ≤ 1 := by
    by_cases hX : X ∈ A
    · simp only [a, Set.indicator_of_mem hX, abs_one, le_refl]
    · simp only [a, Set.indicator_of_notMem hX, abs_zero, zero_le_one]
  have hnegmono : ∀ X Y : C(Set.Icc s t, ℝ), (∀ u, X u ≤ Y u) → -a X ≤ -a Y := by
    intro X Y hXY
    by_cases hY : Y ∈ A
    · have hX : X ∈ A := hAlower hXY hY
      simp only [a, Set.indicator_of_mem hX, Set.indicator_of_mem hY, le_refl]
    · by_cases hX : X ∈ A
      · simp only [a, Set.indicator_of_mem hX, Set.indicator_of_notMem hY]
        norm_num
      · simp only [a, Set.indicator_of_notMem hX, Set.indicator_of_notMem hY, le_refl]
  -- The negative indicator of a decreasing event is an increasing path test.
  have hassoc := integral_mul_ge_mul_integral_brownianBridgeLaw h y x W hW
    w (fun X => -a X) hwm ham.neg hwmono hnegmono hwbound
    ⟨1, fun X => (abs_neg (a X)).trans_le (hab X)⟩
  have hwi : Integrable w Q := hassoc.1
  have hwai : Integrable (fun X => w X * a X) Q := by
    have hh := hassoc.2.2.1.neg
    change Integrable (fun X => -(w X * (-a X))) Q at hh
    simpa only [mul_neg, neg_neg] using hh
  have hpos : 0 < ∫ X, w X ∂Q := by
    apply (integral_pos_iff_support_of_nonneg (fun X => (hwpos X).le) hwi).mpr
    have hsupp : Function.support w = Set.univ := by
      ext X
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (hwpos X).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  refine ⟨hwi, hwai, hpos, ?_⟩
  -- Rewrite the increasing-test inequality as negative correlation with the event.
  have hineq := hassoc.2.2.2
  simp only [integral_neg, mul_neg] at hineq
  have haint : (∫ X, a X ∂Q) = Q.real A := integral_indicator_one hA
  rw [haint] at hineq
  linarith only [hineq]

end PathLaws
