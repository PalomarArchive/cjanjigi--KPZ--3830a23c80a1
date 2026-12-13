module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

open MeasureTheory Filter ContinuousLinearMap
open scoped Convolution Topology ContDiff Pointwise

namespace PathLaws.Polymer.OCY

/-- Normalized bump convolutions approximate uniformly continuous functions uniformly;
this is the uniform version of `ContDiffBump.dist_normed_convolution_le`. -/
theorem normalized_bump_convolution_tendstoUniformly
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    {ι : Type*} {l : Filter ι} (φ : ι → ContDiffBump (0 : G))
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {f : G → ℝ} (hf : UniformContinuous f) :
    TendstoUniformly (fun i => (φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) f l := by
  -- Use one uniform continuity radius at every point.
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ i in l, (φ i).rOut < δ :=
    hφ.eventually (Iio_mem_nhds hδ)
  filter_upwards [hsmall] with i hi x
  -- The normalized bump estimate transfers the common modulus to convolution.
  have hbound := (φ i).dist_normed_convolution_le (μ := μ)
    (g := f) (x₀ := x) (ε := ε / 2) hf.continuous.aestronglyMeasurable
    (fun y hy => (hmod (lt_trans (Metric.mem_ball.mp hy) hi)).le)
  rw [dist_comm]
  exact hbound.trans_lt (half_lt_self hε)

/-- Convolutions with normalized bumps of radius at most one are smooth and have
one common compact support, by `support_convolution_subset_swap` and
`HasCompactSupport.contDiff_convolution_left`. -/
theorem normalized_bump_convolution_common_support
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    {ι : Type*} (φ : ι → ContDiffBump (0 : G))
    (hφ : ∀ i, (φ i).rOut ≤ 1) {f : G → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ K : Set G, IsCompact K ∧ ∀ i,
      ContDiff ℝ ∞ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) ∧
      tsupport ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) ⊆ K ∧
      ∀ x, ConvolutionExistsAt ((φ i).normed μ) f x (lsmul ℝ ℝ) μ := by
  -- Add a closed unit ball to the original compact support.
  let K : Set G := tsupport f + Metric.closedBall (0 : G) 1
  have hK : IsCompact K := hfc.isCompact.add (isCompact_closedBall (0 : G) 1)
  refine ⟨K, hK, fun i => ⟨?_, ?_, ?_⟩⟩
  · -- The smooth compactly supported factor regularizes the convolution.
    exact (φ i).hasCompactSupport_normed.contDiff_convolution_left _
      (φ i).contDiff_normed hf.locallyIntegrable
  · -- The support of a convolution lies in the sum of the supports.
    apply closure_minimal _ hK.isClosed
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := support_convolution_subset_swap (lsmul ℝ ℝ) hx
    refine ⟨y, subset_closure hy, z, ?_, rfl⟩
    have hz' : z ∈ Metric.ball (0 : G) (φ i).rOut := by
      simpa only [(φ i).support_normed_eq] using hz
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz').le.trans (hφ i))
  · -- Compact support of the bump gives integrability at every point.
    exact fun x => (φ i).hasCompactSupport_normed.convolutionExists_left
      (lsmul ℝ ℝ) (φ i).continuous_normed hf.locallyIntegrable x

/-- A bounded continuous directional derivative passes through a compactly
supported convolution, by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`. -/
theorem convolution_hasDerivAt_direction
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    {p f D : G → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hf : Continuous f) (hD : Continuous D) (v : G) (C : ℝ)
    (hbound : ∀ z, ‖D z‖ ≤ C)
    (hderiv : ∀ z t, HasDerivAt (fun s : ℝ => f (z + s • v)) (D (z + t • v)) t)
    (x : G) :
    Integrable (fun a => p a * D (x - a)) μ ∧
    HasDerivAt (fun t : ℝ => (p ⋆[lsmul ℝ ℝ, μ] f) (x + t • v))
      ((p ⋆[lsmul ℝ ℝ, μ] D) x) 0 := by
  -- A compactly supported factor provides an integrable derivative bound.
  have hpint : Integrable (fun a => C * ‖p a‖) μ :=
    (hp.integrable_of_hasCompactSupport hpc).norm.const_mul C
  have hmeas (t : ℝ) : AEStronglyMeasurable
      (fun a => p a * f ((x - a) + t • v)) μ := by
    exact (hp.mul (hf.comp (continuous_const.sub continuous_id |>.add continuous_const))).aestronglyMeasurable
  have hderivmeas : AEStronglyMeasurable (fun a => p a * D ((x - a) + (0 : ℝ) • v)) μ := by
    exact (hp.mul (hD.comp (continuous_const.sub continuous_id |>.add continuous_const))).aestronglyMeasurable
  have hfint : Integrable (fun a => p a * f ((x - a) + (0 : ℝ) • v)) μ := by
    simpa only [zero_smul, add_zero, ConvolutionExistsAt, lsmul_apply, smul_eq_mul] using
      (hpc.convolutionExists_left (lsmul ℝ ℝ) hp hf.locallyIntegrable x)
  -- Differentiate each translated section under the integral.
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t a => p a * f ((x - a) + t • v))
    (F' := fun t a => p a * D ((x - a) + t • v))
    (bound := fun a => C * ‖p a‖) (x₀ := 0) (s := Set.univ)
    Filter.univ_mem (Filter.Eventually.of_forall hmeas) hfint hderivmeas
    (Filter.Eventually.of_forall fun a t _ => by
      rw [norm_mul]
      nlinarith [norm_nonneg (p a), hbound ((x - a) + t • v)]) hpint
    (Filter.Eventually.of_forall fun a t _ => (hderiv (x - a) t).const_mul (p a))
  -- Identify the integral and its derivative as convolutions.
  simpa only [zero_smul, add_zero, convolution_lsmul, smul_eq_mul, sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm] using h

/-- There are smooth bump functions with radii at most one tending to zero,
as in the normalized bump approximation `ContDiffBump.convolution_tendsto_right`. -/
theorem exists_shrinking_unit_bumps
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] :
    ∃ φ : ℕ → ContDiffBump (0 : G),
      (∀ n, (φ n).rOut ≤ 1) ∧ Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
  -- Choose inner and outer radii in a fixed ratio.
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let φ : ℕ → ContDiffBump (0 : G) := fun n =>
    ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  refine ⟨φ, ?_, ?_⟩
  · intro n
    change r n ≤ 1
    dsimp [r]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · -- The outer radii form the standard reciprocal sequence.
    change Tendsto r atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- A directional derivative has support inside that of the original function.
Apply `HasDerivAt.unique` to the zero derivative from local vanishing. -/
theorem directional_derivative_compact_support
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f D : G → ℝ} (hfc : HasCompactSupport f) (v : G)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => f (z + t • v)) (D z) 0) :
    HasCompactSupport D := by
  -- Outside the original support, the translated section vanishes near zero.
  apply hfc.isCompact.of_isClosed_subset (isClosed_tsupport D)
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hxf
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∉ tsupport f := by
    have hcont : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds hxf
    have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using hcont.continuousAt.tendsto (x := (0 : ℝ))
    exact ht.eventually hmem
  have hzero : (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] (fun _ => 0) :=
    hnear.mono (fun _ h => image_eq_zero_of_notMem_tsupport h)
  -- The derivative of that locally zero section is zero.
  have hd0 : HasDerivAt (fun t : ℝ => f (x + t • v)) 0 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hzero
  have : D x = 0 := (hd x).unique hd0
  exact hx this

/-- Simultaneous directional regularization using the normalized bump estimates
`ContDiffBump.dist_normed_convolution_le` and differentiation under the integral.
The direction `u` may be time, while `v` lists the spatial directions; no
second derivative in direction `u` is required. -/
theorem exists_smooth_directional_approximation
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    {I : Type*} (u : G) (v : I → G) (f T : G → ℝ) (D : I → G → ℝ)
    (DD : I → I → G → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hT : Continuous T) (hD : ∀ i, Continuous (D i))
    (hDD : ∀ i j, Continuous (DD i j))
    (ht : ∀ z t, HasDerivAt (fun s : ℝ => f (z + s • u)) (T (z + t • u)) t)
    (hd : ∀ i z t, HasDerivAt (fun s : ℝ => f (z + s • v i))
      (D i (z + t • v i)) t)
    (hdd : ∀ i j z t, HasDerivAt (fun s : ℝ => D i (z + s • v j))
      (DD i j (z + t • v j)) t) :
    ∃ F : ℕ → G → ℝ, ∃ K : Set G, IsCompact K ∧
      (∀ n, ContDiff ℝ ∞ (F n) ∧ tsupport (F n) ⊆ K) ∧
      TendstoUniformly F f atTop ∧
      TendstoUniformly (fun n z => deriv (fun t : ℝ => F n (z + t • u)) 0) T atTop ∧
      (∀ i, TendstoUniformly (fun n z => deriv (fun t : ℝ => F n (z + t • v i)) 0)
        (D i) atTop) ∧
      ∀ i j, TendstoUniformly
        (fun n z => deriv (fun t : ℝ =>
          deriv (fun s : ℝ => F n ((z + t • v j) + s • v i)) 0) 0)
        (DD i j) atTop := by
  classical
  -- The input derivative fields vanish outside the preceding field's support.
  have hTc : HasCompactSupport T := directional_derivative_compact_support hfc u
    (fun z => by simpa only [zero_smul, add_zero] using ht z 0)
  have hDc (i : I) : HasCompactSupport (D i) := directional_derivative_compact_support hfc (v i)
    (fun z => by simpa only [zero_smul, add_zero] using hd i z 0)
  have hDDc (i j : I) : HasCompactSupport (DD i j) :=
    directional_derivative_compact_support (hDc i) (v j)
      (fun z => by simpa only [zero_smul, add_zero] using hdd i j z 0)
  -- The same sequence of normalized bumps works for every field.
  obtain ⟨φ, hφbound, hφlim⟩ := exists_shrinking_unit_bumps (G := G)
  let F : ℕ → G → ℝ := fun n => (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  obtain ⟨K, hK, hKφ⟩ := normalized_bump_convolution_common_support (μ := μ) φ hφbound hf hfc
  refine ⟨F, K, hK, (fun n => ⟨(hKφ n).1, (hKφ n).2.1⟩),
    normalized_bump_convolution_tendstoUniformly (μ := μ) φ hφlim
      (hfc.uniformContinuous_of_continuous hf), ?_, ?_, ?_⟩
  · -- The time derivative is convolution with the original time derivative.
    obtain ⟨C, hC⟩ := hT.bounded_above_of_compact_support hTc
    have heq (n : ℕ) : (fun z => deriv (fun t : ℝ => F n (z + t • u)) 0) =
        ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] T) := by
      funext z
      exact (convolution_hasDerivAt_direction (φ n).continuous_normed
        (φ n).hasCompactSupport_normed hf hT u C hC ht z).2.deriv
    have heqall := funext heq
    rw [heqall]
    exact normalized_bump_convolution_tendstoUniformly (μ := μ) φ hφlim
      (hTc.uniformContinuous_of_continuous hT)
  · intro i
    -- The first spatial derivative is the convolution of the corresponding field.
    obtain ⟨C, hC⟩ := (hD i).bounded_above_of_compact_support (hDc i)
    have heq (n : ℕ) : (fun z => deriv (fun t : ℝ => F n (z + t • v i)) 0) =
        ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] D i) := by
      funext z
      exact (convolution_hasDerivAt_direction (φ n).continuous_normed
        (φ n).hasCompactSupport_normed hf (hD i) (v i) C hC (hd i) z).2.deriv
    have heqall := funext heq
    rw [heqall]
    exact normalized_bump_convolution_tendstoUniformly (μ := μ) φ hφlim
      ((hDc i).uniformContinuous_of_continuous (hD i))
  · intro i j
    -- Apply the same differentiation argument again in the second direction.
    obtain ⟨C, hC⟩ := (hD i).bounded_above_of_compact_support (hDc i)
    obtain ⟨C', hC'⟩ := (hDD i j).bounded_above_of_compact_support (hDDc i j)
    have hfirst (n : ℕ) (z : G) : deriv (fun t : ℝ => F n (z + t • v i)) 0 =
        ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] D i) z :=
      (convolution_hasDerivAt_direction (φ n).continuous_normed
        (φ n).hasCompactSupport_normed hf (hD i) (v i) C hC (hd i) z).2.deriv
    have hsecond (n : ℕ) : (fun z => deriv (fun t : ℝ =>
        deriv (fun s : ℝ => F n ((z + t • v j) + s • v i)) 0) 0) =
        ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] DD i j) := by
      funext z
      simp only [hfirst]
      exact (convolution_hasDerivAt_direction (φ n).continuous_normed
        (φ n).hasCompactSupport_normed (hD i) (hDD i j) (v j) C' hC' (hdd i j) z).2.deriv
    have heqall := funext hsecond
    rw [heqall]
    exact normalized_bump_convolution_tendstoUniformly (μ := μ) φ hφlim
      ((hDDc i j).uniformContinuous_of_continuous (hDD i j))

/-- Approximate sectionwise time and spatial derivatives on one compact support.
The approximation uses `ContDiffBump.dist_normed_convolution_le` for each derivative
field and supplies smooth tests for `exists_toda_row_link_two_moving_forward_identities`.
Only the first time derivative is needed. -/
theorem exists_smooth_time_spatial_approximation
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
    ∃ F : ℕ → ℝ × E → ℝ, ∃ K : Set (ℝ × E), IsCompact K ∧
      (∀ n, ContDiff ℝ ∞ (F n) ∧ tsupport (F n) ⊆ K) ∧
      TendstoUniformly F f atTop ∧
      TendstoUniformly (fun n z => deriv (fun t : ℝ => F n (t, z.2)) z.1) T atTop ∧
      (∀ i, TendstoUniformly (fun n z => deriv (fun s : ℝ =>
        F n (z.1, z.2 + s • v i)) 0) (D i) atTop) ∧
      ∀ i j, TendstoUniformly (fun n z => deriv (fun t : ℝ =>
        deriv (fun s : ℝ => F n (z.1, (z.2 + t • v j) + s • v i)) 0) 0)
        (DD i j) atTop := by
  -- Rewrite the separate sections as directional sections of the product.
  have ht' (z : ℝ × E) (q : ℝ) : HasDerivAt
      (fun s : ℝ => f (z + s • ((1 : ℝ), (0 : E))))
      (T (z + q • ((1 : ℝ), (0 : E)))) q := by
    rcases z with ⟨a, b⟩
    simpa only [Prod.smul_def, Prod.mk_add_mk, smul_eq_mul, mul_one, smul_zero, add_zero, Function.comp_def] using
      (ht (a + q) b).comp q ((hasDerivAt_id q).const_add a)
  have hd' (i : I) (z : ℝ × E) (q : ℝ) : HasDerivAt
      (fun s : ℝ => f (z + s • ((0 : ℝ), v i)))
      (D i (z + q • ((0 : ℝ), v i))) q := by
    rcases z with ⟨a, b⟩
    simpa only [Prod.smul_def, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero] using
      hd i a b q
  have hdd' (i j : I) (z : ℝ × E) (q : ℝ) : HasDerivAt
      (fun s : ℝ => D i (z + s • ((0 : ℝ), v j)))
      (DD i j (z + q • ((0 : ℝ), v j))) q := by
    rcases z with ⟨a, b⟩
    simpa only [Prod.smul_def, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero] using
      hdd i j a b q
  obtain ⟨F, K, hK, hF, hconv, htime, hspace, hsecond⟩ :=
    exists_smooth_directional_approximation (μ := Measure.addHaar)
      ((1 : ℝ), (0 : E)) (fun i => ((0 : ℝ), v i)) f T D DD
      hf hfc hT hD hDD ht' hd' hdd'
  refine ⟨F, K, hK, hF, hconv, ?_, ?_, ?_⟩
  · -- Translation by the time coordinate identifies the scalar derivatives.
    have heq : (fun n z => deriv (fun t : ℝ => F n (t, z.2)) z.1) =
        (fun n z => deriv (fun s : ℝ => F n (z + s • ((1 : ℝ), (0 : E)))) 0) := by
      funext n z
      rcases z with ⟨t, x⟩
      simp only [Prod.smul_def, Prod.mk_add_mk, smul_eq_mul, mul_one, smul_zero,
        add_zero]
      simpa only [add_zero] using (deriv_comp_const_add (fun s : ℝ => F n (s, x)) t 0).symm
    rw [heq]
    exact htime
  · intro i
    -- Product addition identifies each spatial section.
    have heq : (fun n z => deriv (fun s : ℝ => F n (z.1, z.2 + s • v i)) 0) =
        (fun n z => deriv (fun s : ℝ => F n (z + s • ((0 : ℝ), v i))) 0) := by
      funext n z
      rcases z with ⟨t, x⟩
      simp only [Prod.smul_def, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
    rw [heq]
    exact hspace i
  · intro i j
    -- The two spatial translations also identify mixed sections.
    have heq : (fun n z => deriv (fun t : ℝ =>
        deriv (fun s : ℝ => F n (z.1, (z.2 + t • v j) + s • v i)) 0) 0) =
        (fun n z => deriv (fun t : ℝ => deriv (fun s : ℝ =>
          F n ((z + t • ((0 : ℝ), v j)) + s • ((0 : ℝ), v i))) 0) 0) := by
      funext n z
      rcases z with ⟨t, x⟩
      simp only [Prod.smul_def, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
    rw [heq]
    exact hsecond i j

end PathLaws.Polymer.OCY
