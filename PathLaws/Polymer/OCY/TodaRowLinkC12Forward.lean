module

public import PathLaws.Polymer.OCY.TodaMovingC12Approximation
public import PathLaws.Polymer.OCY.TodaRowLinkMovingTests

@[expose] public section

/-! # Compact support for the C12 moving-test transfer -/

open MeasureTheory Set Filter
open scoped ContDiff Topology NNReal

namespace PathLaws.Polymer.OCY

/-- Project the common support supplied by `exists_smooth_time_spatial_approximation`
onto the spatial state space. -/
theorem exists_smooth_time_spatial_approximation_with_spatial_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {I : Type*} (v : I → E)
    (f T : ℝ × E → ℝ) (D : I → ℝ × E → ℝ) (DD : I → I → ℝ × E → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (hT : Continuous T)
    (hD : ∀ i, Continuous (D i)) (hDD : ∀ i j, Continuous (DD i j))
    (ht : ∀ t x, HasDerivAt (fun s : ℝ => f (s, x)) (T (t, x)) t)
    (hd : ∀ i t x q, HasDerivAt (fun s : ℝ => f (t, x + s • v i))
      (D i (t, x + q • v i)) q)
    (hdd : ∀ i j t x q, HasDerivAt (fun s : ℝ => D i (t, x + s • v j))
      (DD i j (t, x + q • v j)) q) :
    ∃ F : ℕ → ℝ × E → ℝ, ∃ B : Set E, IsCompact B ∧
      (∀ n, ContDiff ℝ ∞ (F n) ∧ ∀ t x, x ∉ B → F n (t, x) = 0) ∧
      TendstoUniformly F f atTop ∧
      TendstoUniformly (fun n z => deriv (fun t : ℝ => F n (t, z.2)) z.1) T atTop ∧
      (∀ i, TendstoUniformly (fun n z => deriv (fun s : ℝ =>
        F n (z.1, z.2 + s • v i)) 0) (D i) atTop) ∧
      ∀ i j, TendstoUniformly (fun n z => deriv (fun t : ℝ =>
        deriv (fun s : ℝ => F n (z.1, (z.2 + t • v j) + s • v i)) 0) 0)
        (DD i j) atTop := by
  -- Project the compact support of the one approximating sequence.
  obtain ⟨F, K, hK, hF, hfconv, htconv, hdconv, hddconv⟩ :=
    exists_smooth_time_spatial_approximation v f T D DD hf hfc hT hD hDD ht hd hdd
  refine ⟨F, Prod.snd '' K, hK.image continuous_snd, ?_, hfconv, htconv, hdconv,
    hddconv⟩
  intro n
  refine ⟨(hF n).1, ?_⟩
  intro t x hx
  -- Outside the projection the point is outside the original support.
  by_contra hs
  exact hx ⟨(t, x), (hF n).2 (subset_closure hs), rfl⟩

/-- Derivative fields vanish outside a common closed spatial support, by
local vanishing and uniqueness of the derivatives in
`exists_smooth_time_spatial_approximation`. -/
theorem moving_fields_zero_outside_spatial_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}
    (v : I → E) (f T : ℝ × E → ℝ) (D : I → ℝ × E → ℝ)
    (DD : I → I → ℝ × E → ℝ) (B : Set E) (hB : IsClosed B)
    (hz : ∀ t x, x ∉ B → f (t, x) = 0)
    (ht : ∀ t x, HasDerivAt (fun s : ℝ => f (s, x)) (T (t, x)) t)
    (hd : ∀ i t x q, HasDerivAt (fun s : ℝ => f (t, x + s • v i))
      (D i (t, x + q • v i)) q)
    (hdd : ∀ i j t x q, HasDerivAt (fun s : ℝ => D i (t, x + s • v j))
      (DD i j (t, x + q • v j)) q) :
    ∀ t x, x ∉ B → T (t, x) = 0 ∧ (∀ i, D i (t, x) = 0) ∧
      ∀ i j, DD i j (t, x) = 0 := by
  intro t x hx
  -- Time sections vanish everywhere at a spatial point outside the support.
  have htzero : T (t, x) = 0 := by
    apply (ht t x).unique
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun s => hz s x hx)
  -- Spatial sections remain outside the closed set in a neighborhood of zero.
  have hnear (w : E) : ∀ᶠ s : ℝ in 𝓝 0, x + s • w ∉ B := by
    have hc : Continuous (fun s : ℝ => x + s • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : Bᶜ ∈ 𝓝 x := hB.isOpen_compl.mem_nhds hx
    have hlim : Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using hc.continuousAt.tendsto (x := (0 : ℝ))
    exact hlim.eventually hmem
  have hDzero (s : ℝ) (y : E) (hy : y ∉ B) (i : I) : D i (s, y) = 0 := by
    have hn : ∀ᶠ q : ℝ in 𝓝 0, y + q • v i ∉ B := by
      have hc : Continuous (fun q : ℝ => y + q • v i) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hm : Bᶜ ∈ 𝓝 y := hB.isOpen_compl.mem_nhds hy
      have hl : Tendsto (fun q : ℝ => y + q • v i) (𝓝 0) (𝓝 y) := by
        simpa only [zero_smul, add_zero] using hc.continuousAt.tendsto (x := (0 : ℝ))
      exact hl.eventually hm
    have he : (fun q : ℝ => f (s, y + q • v i)) =ᶠ[𝓝 0] (fun _ => 0) :=
      hn.mono (fun q hq => hz s _ hq)
    have hu := (hd i s y 0).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq he)
    simpa only [zero_smul, add_zero] using hu
  refine ⟨htzero, hDzero t x hx, ?_⟩
  intro i j
  -- Apply the same argument to the first derivative field.
  have he : (fun q : ℝ => D i (t, x + q • v j)) =ᶠ[𝓝 0] (fun _ => 0) :=
    (hnear (v j)).mono (fun q hq => hDzero t _ hq i)
  have hu := (hdd i j t x 0).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq he)
  simpa only [zero_smul, add_zero] using hu

/-- Probability integration preserves uniform convergence, as used in the
expectation bound `toda_smooth_abs_expectation_bound`. -/
theorem probability_expectations_tendstoUniformly
    {E A : Type*} [MeasurableSpace E] (μ : A → Measure E)
    (hp : ∀ a, IsProbabilityMeasure (μ a))
    (F : ℕ → A × E → ℝ) (f : A × E → ℝ)
    (hF : ∀ n a, Integrable (fun x => F n (a, x)) (μ a))
    (hf : ∀ a, Integrable (fun x => f (a, x)) (μ a))
    (hconv : TendstoUniformly F f atTop) :
    TendstoUniformly (fun n a => ∫ x, F n (a, x) ∂μ a)
      (fun a => ∫ x, f (a, x) ∂μ a) atTop := by
  -- One uniform error bound applies to every probability measure in the family.
  rw [Metric.tendstoUniformly_iff] at hconv ⊢
  intro ε hε
  filter_upwards [hconv (ε / 2) (half_pos hε)] with n hn a
  let := hp a
  rw [Real.dist_eq, ← integral_sub (hf a) (hF n a)]
  have hb := norm_integral_le_of_norm_le_const (μ := μ a)
    (f := fun x => f (a, x) - F n (a, x)) (C := ε / 2)
    (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, Real.dist_eq] using (hn (a, x)).le))
  have hb' : |∫ x, (f (a, x) - F n (a, x)) ∂μ a| ≤ ε / 2 := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hb
  exact hb'.trans_lt (half_lt_self hε)

/-- A coefficient bounded on the common support preserves uniform convergence;
this is a coefficient estimate in `toda_mixed_residual_tendstoUniformly`. -/
theorem tendstoUniformly_mul_of_spatial_support
    {E : Type*} (B : Set E) (c : E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ x ∈ B, |c x| ≤ C) (F : ℕ → ℝ × E → ℝ) (f : ℝ × E → ℝ)
    (hout : ∀ n t x, x ∉ B → F n (t, x) = f (t, x))
    (hconv : TendstoUniformly F f atTop) :
    TendstoUniformly (fun n z => c z.2 * F n z) (fun z => c z.2 * f z) atTop := by
  -- Divide the desired error by a positive bound for the coefficient.
  rw [Metric.tendstoUniformly_iff] at hconv ⊢
  intro ε hε
  have hpos : 0 < C + 1 := by linarith
  filter_upwards [hconv (ε / (C + 1)) (div_pos hε hpos)] with n hn z
  by_cases hz : z.2 ∈ B
  · rw [Real.dist_eq, ← mul_sub, abs_mul]
    have he := hn z
    rw [Real.dist_eq] at he
    have hmul : |c z.2| * |f z - F n z| ≤ (C + 1) * |f z - F n z| :=
      mul_le_mul_of_nonneg_right (le_trans (hc z.2 hz) (by linarith)) (abs_nonneg _)
    calc
      |c z.2| * |f z - F n z| ≤ (C + 1) * |f z - F n z| := hmul
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left he hpos
      _ = ε := by field_simp
  · -- Outside the support, the two fields agree exactly.
    rw [hout n z.1 z.2 hz, dist_self]
    exact hε

/-- The drift and logarithmic derivatives in
`exists_toda_row_link_two_moving_forward_identities` are bounded on compact sets. -/
theorem toda_row_link_coefficients_bounded_on_compact (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (B : Set (TodaState (n + 1) × TodaState n)) (hB : IsCompact B) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let b := fun (z : U × V) (i : Fin (n + 1)) => Real.exp (z.1 i.succ - z.2 i)
    let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    (∀ j, ∃ C : ℝ, ∀ z ∈ B, |d z j| ≤ C) ∧
    (∀ i, ∃ C : ℝ, ∀ z ∈ B, |γ z.2 i| ≤ C) := by
  intro U V b d γ
  -- Smoothness and positivity give continuous logarithmic derivatives.
  have hgamma (i : Fin (n + 1)) : Continuous (fun z : U × V => γ z.2 i) := by
    have hn : Continuous (fun y : V => fderiv ℝ ψ y (Pi.single i 1)) :=
      ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact (hn.comp continuous_snd).div (hψ.continuous.comp continuous_snd)
      (fun z => (hpos z.2).ne')
  -- Each drift coordinate is a finite combination of continuous exponentials.
  have hb (i : Fin (n + 1)) : Continuous (fun z : U × V => b z i) := by
    exact Real.continuous_exp.comp (((continuous_apply i.succ).comp
      (continuous_fst : Continuous (Prod.fst : U × V → U))).sub
      ((continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : U × V → V))))
  have hd (j : Fin (n + 2)) : Continuous (fun z : U × V => d z j) := by
    change Continuous (fun z : U × V => (Fin.snoc (b z) 0 : U) j - (Fin.cons 0 (b z) : U) j)
    apply Continuous.sub
    · cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : U × V => (0 : ℝ)))
      | cast i => simpa only [Fin.snoc_castSucc] using hb i
    · cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : U × V => (0 : ℝ)))
      | succ i => simpa only [Fin.cons_succ] using hb i
  -- Compactness supplies bounds, including when the compact set is empty.
  constructor
  · intro j
    obtain ⟨C, hC⟩ := hB.bddAbove_image (hd j).abs.continuousOn
    exact ⟨C, fun z hz => hC ⟨z, hz, rfl⟩⟩
  · intro i
    obtain ⟨C, hC⟩ := hB.bddAbove_image (hgamma i).abs.continuousOn
    exact ⟨C, fun z hz => hC ⟨z, hz, rfl⟩⟩

/-- Finite directional sums preserve uniform convergence when coefficients are bounded
on the support, as used in `toda_mixed_residual_tendstoUniformly`. -/
theorem tendstoUniformly_finite_directional_sum
    {E I : Type*} [Fintype I] (B : Set E) (c : I → E → ℝ)
    (F : ℕ → I → ℝ × E → ℝ) (f : I → ℝ × E → ℝ)
    (hc : ∀ i, ∃ C : ℝ, ∀ x ∈ B, |c i x| ≤ C)
    (hout : ∀ n i t x, x ∉ B → F n i (t, x) = f i (t, x))
    (hconv : ∀ i, TendstoUniformly (fun n => F n i) (f i) atTop) :
    TendstoUniformly (fun n z => ∑ i, c i z.2 * F n i z)
      (fun z => ∑ i, c i z.2 * f i z) atTop := by
  classical
  -- Each term converges uniformly using its bound on the support.
  have hterm (i : I) : TendstoUniformly (fun n z => c i z.2 * F n i z)
      (fun z => c i z.2 * f i z) atTop := by
    obtain ⟨C, hC⟩ := hc i
    apply tendstoUniformly_mul_of_spatial_support B (c i) (max C 0) (le_max_right _ _)
    · intro x hx
      exact (hC x hx).trans (le_max_left _ _)
    · exact fun n t x hx => hout n i t x hx
    · exact hconv i
  -- Induct over the finite set of directions.
  have hs (s : Finset I) : TendstoUniformly (fun n z => ∑ i ∈ s, c i z.2 * F n i z)
      (fun z => ∑ i ∈ s, c i z.2 * f i z) atTop := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      exact Filter.Eventually.of_forall (fun _ _ => by simpa only [Finset.sum_empty, dist_self] using hε)
    | @insert i s hi ih =>
      have h := (hterm i).add ih
      have heF : ((fun n z => c i z.2 * F n i z) +
          (fun n z => ∑ j ∈ s, c j z.2 * F n j z)) =
          (fun n z => c i z.2 * F n i z + ∑ j ∈ s, c j z.2 * F n j z) := by
        funext n z
        simp only [Pi.add_apply]
      have hef : ((fun z => c i z.2 * f i z) +
          (fun z => ∑ j ∈ s, c j z.2 * f j z)) =
          (fun z => c i z.2 * f i z + ∑ j ∈ s, c j z.2 * f j z) := by
        funext z
        simp only [Pi.add_apply]
      rw [heF, hef] at h
      simpa only [Finset.sum_insert hi] using h
  exact hs Finset.univ

/-- A uniform limit of integrable functions on a finite measure space is
integrable, as needed for the time expectations in
`exists_toda_row_link_two_moving_forward_identities`. -/
theorem integrable_of_uniform_limit_on_finite_measure
    {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (F : ℕ → E → ℝ) (f : E → ℝ) (hF : ∀ n, Integrable (F n) μ)
    (hconv : TendstoUniformly F f atTop) : Integrable f μ := by
  -- Pointwise convergence of measurable approximants gives measurability.
  have hmeas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hF n).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun x => hconv.tendsto_at x))
  -- One approximant within distance one supplies an integrable majorant.
  have he := (Metric.tendstoUniformly_iff.mp hconv) 1 zero_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  have hbound (x : E) : ‖f x‖ ≤ ‖F N x‖ + 1 := by
    have h := hN N le_rfl x
    rw [Real.dist_eq] at h
    have htri := abs_add_le (f x - F N x) (F N x)
    rw [sub_add_cancel] at htri
    simp only [Real.norm_eq_abs]
    linarith
  have hmajor : Integrable (fun x => ‖F N x‖ + 1) μ :=
    (hF N).norm.add (integrable_const 1)
  exact hmajor.mono' hmeas (Filter.Eventually.of_forall hbound)

/-- Uniform convergence permits passage under a finite measure integral, the
limit step used with `exists_toda_row_link_two_moving_forward_identities`. -/
theorem integral_tendsto_of_uniform_limit_on_finite_measure
    {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (F : ℕ → E → ℝ) (f : E → ℝ) (hF : ∀ n, Integrable (F n) μ)
    (hconv : TendstoUniformly F f atTop) :
    Integrable f μ ∧ Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hf := integrable_of_uniform_limit_on_finite_measure μ F f hF hconv
  refine ⟨hf, ?_⟩
  -- Scale the uniform error by the finite mass of the measure.
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  have hp : 0 < μ.real univ + 1 := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp hconv) (ε / (μ.real univ + 1)) (div_pos hε hp))
  refine ⟨N, fun n hn => ?_⟩
  have hb := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => F n x - f x) (C := ε / (μ.real univ + 1))
    (Filter.Eventually.of_forall (fun x => by
      have h := hN n hn x
      rw [Real.dist_eq, abs_sub_comm] at h
      simpa only [Real.norm_eq_abs] using h.le))
  rw [Real.dist_eq, ← integral_sub (hF n) hf]
  have hb' : |∫ x, (F n x - f x) ∂μ| ≤
      (ε / (μ.real univ + 1)) * μ.real univ := by
    simpa only [Real.norm_eq_abs] using hb
  calc
    |∫ x, (F n x - f x) ∂μ| ≤ (ε / (μ.real univ + 1)) * μ.real univ := hb'
    _ < (ε / (μ.real univ + 1)) * (μ.real univ + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (div_pos hε hp)
    _ = ε := by field_simp

/-- Pass the endpoint identity through uniform convergence, as in the limit of
`exists_toda_row_link_two_moving_forward_identities`. -/
theorem endpoint_identity_of_uniform_limit_on_finite_measure
    {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (F : ℕ → E → ℝ) (f : E → ℝ) (hF : ∀ n, Integrable (F n) μ)
    (hconv : TendstoUniformly F f atTop) (a b : ℕ → ℝ) (a₀ b₀ : ℝ)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hid : ∀ n, a n - b n = ∫ x, F n x ∂μ) :
    Integrable f μ ∧ a₀ - b₀ = ∫ x, f x ∂μ := by
  -- Both sides converge, so uniqueness of limits transfers the equality.
  obtain ⟨hf, hright⟩ := integral_tendsto_of_uniform_limit_on_finite_measure μ F f hF hconv
  refine ⟨hf, ?_⟩
  have hleft : Tendsto (fun n => a n - b n) atTop (𝓝 (a₀ - b₀)) := ha.sub hb
  have heq : (fun n => a n - b n) = (fun n => ∫ x, F n x ∂μ) := funext hid
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

/-- Directional derivatives in `exists_smooth_time_spatial_approximation`
agree with the first and mixed differentials of a smooth spatial slice. -/
theorem smooth_spatial_line_derivatives_eq_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × E → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ) (x v w : E) :
    deriv (fun s : ℝ => F (t, x + s • v)) 0 =
        fderiv ℝ (fun y => F (t, y)) x v ∧
      deriv (fun q : ℝ => deriv (fun s : ℝ => F (t, (x + q • w) + s • v)) 0) 0 =
        fderiv ℝ (fun y => fderiv ℝ (fun z => F (t, z)) y v) x w := by
  -- Differentiate the affine line through each spatial point.
  have hs : ContDiff ℝ ∞ (fun y => F (t, y)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hfirst (y : E) : deriv (fun s : ℝ => F (t, y + s • v)) 0 =
      fderiv ℝ (fun z => F (t, z)) y v := by
    simpa only [zero_smul, add_zero] using
      (hs.differentiable (by simp) (y + (0 : ℝ) • v)).deriv_comp_add_smul
  refine ⟨hfirst x, ?_⟩
  -- The first directional differential is itself smooth, so repeat the argument.
  have hs' : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => F (t, z)) y v) :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp_rw [hfirst]
  simpa only [zero_smul, add_zero] using
    (hs'.differentiable (by simp) (x + (0 : ℝ) • w)).deriv_comp_add_smul

/-- The time derivative in `exists_smooth_time_spatial_approximation` is the
time component used by `exists_toda_row_link_two_moving_forward_identities`. -/
theorem smooth_time_derivative_eq_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × E → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : E) :
    deriv (fun s : ℝ => F (s, x)) t = fderiv ℝ F (t, x) (1, 0) := by
  -- Compose the full differential with the unit-time affine line.
  have hi : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hi)).deriv

/-- The literal mixed Toda residual in
`exists_toda_row_link_two_moving_forward_identities` converges uniformly when
its time and directional derivative fields do, on one common spatial support. -/
theorem toda_mixed_residual_tendstoUniformly (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (B : Set (TodaState (n + 1) × TodaState n)) (hB : IsCompact B)
    (A : ℕ → ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (a : ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (D : ℕ → (Fin (n + 2) ⊕ Fin (n + 1)) →
      ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (d₀ : (Fin (n + 2) ⊕ Fin (n + 1)) →
      ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (DD : ℕ → (Fin (n + 2) ⊕ Fin (n + 1)) →
      (Fin (n + 2) ⊕ Fin (n + 1)) → ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (dd : (Fin (n + 2) ⊕ Fin (n + 1)) →
      (Fin (n + 2) ⊕ Fin (n + 1)) → ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (hA : TendstoUniformly A a atTop)
    (hD : ∀ i, TendstoUniformly (fun k => D k i) (d₀ i) atTop)
    (hDD : ∀ i j, TendstoUniformly (fun k => DD k i j) (dd i j) atTop)
    (hzD : ∀ k i t z, z ∉ B → D k i (t, z) = d₀ i (t, z))
    (hzDD : ∀ k i j t z, z ∉ B → DD k i j (t, z) = dd i j (t, z)) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let b := fun (z : U × V) (i : Fin (n + 1)) => Real.exp (z.1 i.succ - z.2 i)
    let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let R := fun (a : ℝ × (U × V) → ℝ)
      (D : (Fin (n + 2) ⊕ Fin (n + 1)) → ℝ × (U × V) → ℝ)
      (DD : (Fin (n + 2) ⊕ Fin (n + 1)) →
        (Fin (n + 2) ⊕ Fin (n + 1)) → ℝ × (U × V) → ℝ) (p : ℝ × (U × V)) =>
      a p + ((1 / 2 : ℝ) * ((∑ j, DD (.inl j) (.inl j) p) +
        ∑ i, DD (.inr i) (.inr i) p) +
        (∑ i, DD (.inl i.castSucc) (.inr i) p) +
        (∑ j, d p.2 j * D (.inl j) p) +
        ∑ i, γ p.2.2 i * (D (.inr i) p + D (.inl i.castSucc) p))
    TendstoUniformly (fun k => R (A k) (D k) (DD k)) (R a d₀ dd) atTop := by
  classical
  intro U V b d γ R
  -- The common compact set controls both families of unbounded coefficients.
  obtain ⟨hd, hγ⟩ := toda_row_link_coefficients_bounded_on_compact n ψ hψ hpos B hB
  have hsum {I : Type} [Fintype I]
      (F : ℕ → I → ℝ × (U × V) → ℝ) (f : I → ℝ × (U × V) → ℝ)
      (hc : ∀ i, TendstoUniformly (fun k => F k i) (f i) atTop)
      (hz : ∀ k i t z, z ∉ B → F k i (t, z) = f i (t, z)) :
      TendstoUniformly (fun k p => ∑ i, F k i p) (fun p => ∑ i, f i p) atTop := by
    simpa only [one_mul] using tendstoUniformly_finite_directional_sum B
      (fun _ _ => 1) F f (fun _ => ⟨1, fun _ _ => by norm_num⟩) hz hc
  -- Transfer the two diagonal covariance sums and the mixed covariance sum.
  have hxx := hsum (I := Fin (n + 2)) (fun k (j : Fin (n + 2)) => DD k (.inl j) (.inl j))
    (fun j => dd (.inl j) (.inl j)) (fun j => hDD (.inl j) (.inl j)) (fun k j => hzDD k (.inl j) (.inl j))
  have hyy := hsum (I := Fin (n + 1)) (fun k (i : Fin (n + 1)) => DD k (.inr i) (.inr i))
    (fun i => dd (.inr i) (.inr i)) (fun i => hDD (.inr i) (.inr i)) (fun k i => hzDD k (.inr i) (.inr i))
  have hxy := hsum (I := Fin (n + 1)) (fun k (i : Fin (n + 1)) => DD k (.inl i.castSucc) (.inr i))
    (fun i => dd (.inl i.castSucc) (.inr i)) (fun i => hDD (.inl i.castSucc) (.inr i)) (fun k i => hzDD k (.inl i.castSucc) (.inr i))
  have hhalf := tendstoUniformly_mul_of_spatial_support (Set.univ : Set (U × V))
    (fun _ => (1 / 2 : ℝ)) 1 zero_le_one (fun _ _ => by norm_num)
    (fun k p => (∑ j, DD k (.inl j) (.inl j) p) + ∑ i, DD k (.inr i) (.inr i) p)
    (fun p => (∑ j, dd (.inl j) (.inl j) p) + ∑ i, dd (.inr i) (.inr i) p)
    (fun _ _ z hz => False.elim (hz (Set.mem_univ z))) (hxx.add hyy)
  -- Transfer the drift sums, including both directions of the logarithmic term.
  have hdrift := tendstoUniformly_finite_directional_sum B (fun j z => d z j)
    (fun k j => D k (.inl j)) (fun j => d₀ (.inl j)) hd
    (fun k j => hzD k _) (fun j => hD _)
  have hlog := tendstoUniformly_finite_directional_sum B (fun i z => γ z.2 i)
    (fun k i p => D k (.inr i) p + D k (.inl i.castSucc) p)
    (fun i p => d₀ (.inr i) p + d₀ (.inl i.castSucc) p) hγ
    (fun k i t z hz => by rw [hzD k _ t z hz, hzD k _ t z hz])
    (fun i => (hD (.inr i)).add (hD (.inl i.castSucc)))
  -- Combine the literal time, covariance, mixed, and drift terms.
  exact hA.add (((hhalf.add hxy).add hdrift).add hlog)

/-- Uniform convergence on the time interval passes the endpoint equation in
`exists_toda_row_link_two_moving_forward_identities` to the limit. Integrability
of the limit expectation follows from the smooth expectations, without a
continuity or measurability premise on that limit. -/
theorem endpoint_identity_of_uniform_limit_on_interval
    (T : ℝ≥0) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hF : ∀ k, IntervalIntegrable (F k) volume 0 T)
    (hconv : TendstoUniformlyOn F f atTop (Icc 0 (T : ℝ)))
    (a b : ℕ → ℝ) (a₀ b₀ : ℝ)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hid : ∀ k, a k - b k = ∫ s : ℝ in 0..T, F k s) :
    IntervalIntegrable f volume 0 T ∧
      a₀ - b₀ = ∫ s : ℝ in 0..T, f s := by
  classical
  let S := Icc (0 : ℝ) (T : ℝ)
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let F' := fun k => S.indicator (F k)
  let f' := S.indicator f
  -- Extend by zero to use the finite-measure uniform limit theorem.
  have hc : TendstoUniformly F' f' atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) ε hε] with k hk s
    by_cases hs : s ∈ S
    · simpa only [F', f', Set.indicator_of_mem hs] using hk s hs
    · simpa only [F', f', Set.indicator_of_notMem hs, dist_self] using hε
  have heq (g : ℝ → ℝ) : S.indicator g =ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hmem : s ∈ S := ⟨hs.1.le, hs.2⟩
    exact Set.indicator_of_mem hmem g
  have hi (k : ℕ) : Integrable (F' k) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mp (hF k)).congr
      (heq (F k)).symm
  have hid' (k : ℕ) : a k - b k = ∫ s, F' k s ∂μ := by
    -- Endpoints have the same oriented and restricted integral, also for T = 0.
    rw [hid k, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (T : ℝ) from T.property)]
    exact (integral_congr_ae (heq (F k))).symm
  obtain ⟨hf', hlim⟩ := endpoint_identity_of_uniform_limit_on_finite_measure
    μ F' f' hi hc a b a₀ b₀ ha hb hid'
  -- Transfer integrability and the integral back from the zero extension.
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr
    (hf'.congr (heq f)), ?_⟩
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (T : ℝ) from T.property)]
  exact hlim.trans (integral_congr_ae (heq f))

/-- Probability expectations and endpoints pass to uniform limits in the
moving identity of `exists_toda_row_link_two_moving_forward_identities`.
The smooth identity supplies all time integrability used in this transfer. -/
theorem moving_forward_of_uniform_limits
    {E : Type*} [MeasurableSpace E] (μ : ℝ≥0 → Measure E)
    (hp : ∀ t, IsProbabilityMeasure (μ t)) (T : ℝ≥0)
    (F R : ℕ → ℝ × E → ℝ) (f r : ℝ × E → ℝ)
    (hF : TendstoUniformly F f atTop) (hR : TendstoUniformly R r atTop)
    (hid : ∀ k,
      Integrable (fun z => F k (T, z)) (μ T) ∧
      Integrable (fun z => F k (0, z)) (μ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z => R k (t, z)) (μ t.toNNReal)) ∧
      IntervalIntegrable (fun t : ℝ => ∫ z, R k (t, z) ∂μ t.toNNReal) volume 0 T ∧
      (∫ z, F k (T, z) ∂μ T) - (∫ z, F k (0, z) ∂μ 0) =
        ∫ t : ℝ in 0..T, ∫ z, R k (t, z) ∂μ t.toNNReal) :
    Integrable (fun z => f (T, z)) (μ T) ∧
    Integrable (fun z => f (0, z)) (μ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z => r (t, z)) (μ t.toNNReal)) ∧
    IntervalIntegrable (fun t : ℝ => ∫ z, r (t, z) ∂μ t.toNNReal) volume 0 T ∧
    (∫ z, f (T, z) ∂μ T) - (∫ z, f (0, z) ∂μ 0) =
      ∫ t : ℝ in 0..T, ∫ z, r (t, z) ∂μ t.toNNReal := by
  -- Finite probability mass transfers slice integrability and endpoint limits.
  have hs (t : ℝ≥0) (hi : ∀ k, Integrable (fun z => F k (t, z)) (μ t)) :
      Integrable (fun z => f (t, z)) (μ t) ∧
      Tendsto (fun k => ∫ z, F k (t, z) ∂μ t) atTop
        (𝓝 (∫ z, f (t, z) ∂μ t)) := by
    let := hp t
    exact integral_tendsto_of_uniform_limit_on_finite_measure (μ t) _ _ hi
      (hF.comp (fun z => ((t : ℝ), z)))
  obtain ⟨hterminal, hterminalConv⟩ := hs T (fun k => (hid k).1)
  obtain ⟨hinitial, hinitialConv⟩ := hs 0 (fun k => (hid k).2.1)
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Integrable (fun z => r (t, z)) (μ t.toNNReal) := by
    let := hp t.toNNReal
    exact integrable_of_uniform_limit_on_finite_measure (μ t.toNNReal) _ _
      (fun k => (hid k).2.2.1 t ht) (hR.comp (fun z => (t, z)))
  -- Restrict the uniform expectation estimate to precisely the time interval.
  let S := Icc (0 : ℝ) (T : ℝ)
  have he := probability_expectations_tendstoUniformly
    (fun t : S => μ t.1.toNNReal) (fun t => hp t.1.toNNReal)
    (fun k (p : S × E) => R k (p.1.1, p.2))
    (fun p : S × E => r (p.1.1, p.2))
    (fun k t => (hid k).2.2.1 t.1 t.2) (fun t => hr t.1 t.2)
    (hR.comp (fun p : S × E => (p.1.1, p.2)))
  have heOn : TendstoUniformlyOn
      (fun (k : ℕ) (t : ℝ) => ∫ z, R k (t, z) ∂μ t.toNNReal)
      (fun t : ℝ => ∫ z, r (t, z) ∂μ t.toNNReal) atTop S :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr he
  -- Uniform convergence and smooth interval integrability justify the time limit.
  obtain ⟨htime, heq⟩ := endpoint_identity_of_uniform_limit_on_interval T _ _
    (fun k => (hid k).2.2.2.1) heOn _ _ _ _ hterminalConv hinitialConv
    (fun k => (hid k).2.2.2.2)
  exact ⟨hterminal, hinitial, hr, htime, heq⟩

end PathLaws.Polymer.OCY
