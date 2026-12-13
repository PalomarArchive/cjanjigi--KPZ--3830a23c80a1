module

public import PathLaws.Polymer.OCY.TodaRowLiftStoppedMesh
public import PathLaws.Measure.RationalRiemannSums

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ContDiff Topology

namespace PathLaws.Polymer.OCY
open RowLiftAux

private theorem compact_support_sum {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    (g : ι → E → ℝ) (hg : ∀ i, HasCompactSupport (g i)) :
    HasCompactSupport (fun x => ∑ i, g i x) := by
  classical
  simpa only [← Finset.sum_fn] using
    (HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => hg i))

private theorem compact_support_mul {E : Type*} [TopologicalSpace E]
    (a g : E → ℝ) (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => a x * g x) := by
  have h : HasCompactSupport (a * g) := HasCompactSupport.mul_left (f := a) hg
  exact h

private theorem generator_support_generic {E ι κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] [Fintype κ]
    (f : E → ℝ) (hf : HasCompactSupport f) (X : ι → E) (Y : κ → E)
    (a : κ → ι) (d : ι → E → ℝ) (γ : κ → E → ℝ) :
    HasCompactSupport (fun z =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i, fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
      (∑ i, fderiv ℝ (fun p => fderiv ℝ f p (X (a i))) z (Y i)) +
      (∑ j, d j z * fderiv ℝ f z (X j)) +
      ∑ i, γ i z * (fderiv ℝ f z (Y i) + fderiv ℝ f z (X (a i)))) := by
  classical
  -- Fixed directional derivatives retain compact support.
  have hfirst (v : E) : HasCompactSupport (fun z => fderiv ℝ f z v) := hf.fderiv_apply ℝ v
  have hsecond (v w : E) : HasCompactSupport
      (fun z => fderiv ℝ (fun p => fderiv ℝ f p v) z w) :=
    (hfirst v).fderiv_apply ℝ w
  -- The covariance, mixed, and drift sums retain that support.
  have hxx := compact_support_sum (fun j z => fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j))
    (fun j => hsecond (X j) (X j))
  have hyy := compact_support_sum (fun i z => fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i))
    (fun i => hsecond (Y i) (Y i))
  have hxy := compact_support_sum (fun i z => fderiv ℝ (fun p => fderiv ℝ f p (X (a i))) z (Y i))
    (fun i => hsecond (X (a i)) (Y i))
  have hd := compact_support_sum (fun j z => d j z * fderiv ℝ f z (X j))
    (fun j => compact_support_mul (d j) (fun z => fderiv ℝ f z (X j)) (hfirst (X j)))
  have hg := compact_support_sum (fun i z => γ i z *
      (fderiv ℝ f z (Y i) + fderiv ℝ f z (X (a i))))
    (fun i => compact_support_mul (γ i)
      (fun z => fderiv ℝ f z (Y i) + fderiv ℝ f z (X (a i)))
      ((hfirst (Y i)).add (hfirst (X (a i)))))
  have hscaled := compact_support_mul (fun _ : E => (1 / 2 : ℝ)) _ (hxx.add hyy)
  exact ((hscaled.add hxy).add hd).add hg

/-- The generator expression in `exists_finite_start_toda_row_lift_stopped_mesh`
has compact support whenever the test does. -/
theorem toda_row_lift_generator_expression_compact_support (n : ℕ)
    (ψ : TodaState n → ℝ) (f : TodaState (n + 1) × TodaState n → ℝ)
    (hfc : HasCompactSupport f) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (z : U × V) (i : Fin (n + 1)) => Real.exp (z.1 i.succ - z.2 i)
    let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    HasCompactSupport (fun z : U × V =>
      (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
      (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
      ∑ i : Fin (n + 1), γ z.2 i *
        (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))) := by
  intro U V X Y b d γ
  -- Apply the generic support calculation to the actual joint directions and coefficients.
  exact generator_support_generic f hfc X Y Fin.castSucc (fun j z => d z j)
    (fun i z => γ z.2 i)


/-- The compact test and the full generator expression in
`exists_finite_start_toda_row_lift_stopped_mesh` are globally bounded. -/
theorem toda_row_lift_generator_expression_bounds (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (z : U × V) (i : Fin (n + 1)) => Real.exp (z.1 i.succ - z.2 i)
    let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun z : U × V =>
      (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
      (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
      ∑ i : Fin (n + 1), γ z.2 i *
        (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))
    ∃ B C : ℝ, (∀ z, ‖f z‖ ≤ B) ∧ (∀ z, ‖G z‖ ≤ C) := by
  intro U V X Y b d γ G
  -- Continuous compactly supported functions admit global bounds.
  have hc : HasCompactSupport G := toda_row_lift_generator_expression_compact_support n ψ f hfc
  have hcont : Continuous G := toda_row_lift_generator_expression_continuous n ψ hψ hpos f hf
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hcont
  exact ⟨B, C, hB, hC⟩

/-- The stopped generator sum in `exists_finite_start_toda_row_lift_stopped_mesh`
differs from the full sum by at most the horizon times the generator bound. -/
theorem toda_row_lift_stopped_generator_sum_error (m : ℕ) (h C : ℝ)
    (hh : 0 ≤ h) (hC : 0 ≤ C) (a g : ℕ → ℝ)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hg : ∀ i, |g i| ≤ C) :
    |h * (∑ i ∈ Finset.range m, g i) -
      h * (∑ i ∈ Finset.range m, a i * g i)| ≤ h * (m : ℝ) * C := by
  -- Each omitted summand is either zero or one bounded generator value.
  have hterm (i : ℕ) : |g i - a i * g i| ≤ C := by
    rcases ha i with hzero | hone
    · simpa only [hzero, zero_mul, sub_zero] using hg i
    · simpa only [hone, one_mul, sub_self, abs_zero] using hC
  have hsum : |∑ i ∈ Finset.range m, (g i - a i * g i)| ≤ (m : ℝ) * C := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, |g i - a i * g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range m, C := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (m : ℝ) * C := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Pull the common mesh width through the difference and use its nonnegativity.
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hh]
  calc
    _ ≤ h * ((m : ℝ) * C) := mul_le_mul_of_nonneg_left hsum hh
    _ = h * (m : ℝ) * C := by ring

/-- The left uniform sums along a continuous finite-horizon path converge to its
occupation integral, using `uniform_left_sums_tendsto` and
`FeynmanKacRegularityAux.occupation_integral_eq_interval`. -/
theorem toda_row_lift_path_uniform_sums (T : ℝ≥0) (hT : 0 < T)
    (g : C(Iic T, ℝ)) :
    Integrable g (occupationTimeMeasure T) ∧
    Tendsto (fun k : ℕ => ((T : ℝ) / (k + 1 : ℕ)) *
      ∑ i ∈ Finset.range (k + 1),
        g ⟨((min i (k + 1) : ℕ) : ℝ≥0) * (T / (k + 1)),
          (by change ((min i (k + 1) : ℕ) : ℝ≥0) * (T / (k + 1)) ≤ T; simpa only [Nat.cast_add, Nat.cast_one] using ((toda_row_lift_stopped_mesh_grid T (k + 1) (Nat.succ_pos k)).1 (min i (k + 1)) (Nat.min_le_right _ _)))⟩)
      atTop (𝓝 (∫ u, g u ∂occupationTimeMeasure T)) := by
  let G : ℝ → ℝ := fun r => g (rowClamp T r)
  have hG : Continuous G := g.continuous.comp (rowClamp T).continuous
  -- Convert the real interval integral to the literal occupation measure.
  have he := FeynmanKacRegularityAux.occupation_integral_eq_interval G hG T
  have hclamp (u : Iic T) : rowClamp T (u.1 : ℝ) = u := by
    apply Subtype.ext
    simp only [rowClamp, ContinuousMap.coe_mk, Real.toNNReal_coe]
    exact min_eq_left u.2
  have hi : Integrable g (occupationTimeMeasure T) := by
    simpa only [G, hclamp] using he.1
  have hint : (∫ r in (0 : ℝ)..(T : ℝ), G r) =
      ∫ u, g u ∂occupationTimeMeasure T := by
    simpa only [G, hclamp] using he.2.2.symm
  refine ⟨hi, ?_⟩
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hlimit := (PathLaws.uniform_left_sums_tendsto G hG 0 T ht).2
  rw [hint] at hlimit
  simp only [sub_zero, zero_add] at hlimit
  -- Every left grid point is within the horizon, so the clamp is inactive.
  convert hlimit using 1
  funext k
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have him : i ≤ k + 1 := Nat.le_of_lt (Finset.mem_range.mp hi)
  have hgrid := (toda_row_lift_stopped_mesh_grid T (k + 1) (Nat.succ_pos k)).1 i him
  have heq : rowClamp T (0 + ((T : ℝ) - 0) / (k + 1 : ℕ) * (i : ℝ)) =
      (⟨((min i (k + 1) : ℕ) : ℝ≥0) * (T / (k + 1)),
        (by change ((min i (k + 1) : ℕ) : ℝ≥0) * (T / (k + 1)) ≤ T; simpa only [Nat.cast_add, Nat.cast_one] using ((toda_row_lift_stopped_mesh_grid T (k + 1) (Nat.succ_pos k)).1 (min i (k + 1)) (Nat.min_le_right _ _)))⟩ : Iic T) := by
    apply Subtype.ext
    simp only [rowClamp, ContinuousMap.coe_mk, zero_add, sub_zero, Nat.min_eq_left him]
    have hcoe : (0 : ℝ) ≤ (T : ℝ) / (k + 1 : ℕ) * i := by positivity
    apply NNReal.eq
    simp only [NNReal.coe_min, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      Real.coe_toNNReal _ hcoe]
    have hgrid' : (i : ℝ) * ((T : ℝ) / (k + 1 : ℕ)) ≤ T := by exact_mod_cast hgrid
    rw [min_eq_left (by nlinarith [hgrid'])]
    push_cast
    ring
  simpa only [zero_add, sub_zero, G] using (congrArg g heq).symm

/-- A stopped residual controls the full residual up to the escape probability.
This is the expectation estimate used with
`exists_finite_start_toda_row_lift_stopped_mesh` and
`toda_row_lift_compact_containment`. -/
theorem toda_row_lift_escape_expectation_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) (hE : MeasurableSet E)
    (R S : Ω → ℝ) (hR : Integrable R μ) (hS : Integrable S μ)
    (C ε : ℝ) (hSbound : |(∫ x, S x ∂μ)| ≤ ε)
    (hoff : ∀ x ∉ E, R x = S x)
    (hon : ∀ x ∈ E, |R x - S x| ≤ C) :
    |(∫ x, R x ∂μ)| ≤ ε + C * μ.real E := by
  let b : Ω → ℝ := E.indicator (fun _ => C)
  have hb : Integrable b μ := (integrable_const C).indicator hE
  -- The integrable difference vanishes off the measurable escape event.
  have hpoint : ∀ x, |R x - S x| ≤ b x := by
    intro x
    by_cases hx : x ∈ E
    · simpa only [b, Set.indicator_of_mem hx] using hon x hx
    · simp only [b, Set.indicator_of_notMem hx, hoff x hx, sub_self, abs_zero, le_refl]
  have hdiff : |(∫ x, R x ∂μ) - ∫ x, S x ∂μ| ≤ C * μ.real E := by
    rw [← integral_sub hR hS]
    calc
      _ ≤ ∫ x, |R x - S x| ∂μ := by
        simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun x => R x - S x))
      _ ≤ ∫ x, b x ∂μ := integral_mono_ae (hR.sub hS).norm hb (ae_of_all μ hpoint)
      _ = C * μ.real E := by
        rw [show b = E.indicator (fun _ => C) from rfl, integral_indicator_const C hE]
        simp only [smul_eq_mul, mul_comm]
  -- Add the stopped residual estimate after applying the triangle inequality.
  have htri : |(∫ x, R x ∂μ)| ≤
      |(∫ x, R x ∂μ) - ∫ x, S x ∂μ| + |(∫ x, S x ∂μ)| := by
    calc
      _ = |((∫ x, R x ∂μ) - ∫ x, S x ∂μ) + ∫ x, S x ∂μ| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith

/-- The stopped residual in `exists_finite_start_toda_row_lift_stopped_mesh`
differs from the full residual by a bound independent of the stopping index. -/
theorem toda_row_lift_stopped_residual_error (m τ : ℕ) (h B C : ℝ)
    (hh : 0 ≤ h) (hC : 0 ≤ C) (a g v : ℕ → ℝ)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hg : ∀ i, |g i| ≤ C)
    (hv : ∀ i, |v i| ≤ B) :
    |(v m - v 0 - h * (∑ i ∈ Finset.range m, g i)) -
      (v τ - v 0 - h * (∑ i ∈ Finset.range m, a i * g i))| ≤
        2 * B + h * (m : ℝ) * C := by
  -- The terminal values each satisfy the same compact-test bound.
  have hvbound : |v m - v τ| ≤ 2 * B := by
    calc
      _ ≤ |v m| + |v τ| := abs_sub _ _
      _ ≤ B + B := add_le_add (hv m) (hv τ)
      _ = 2 * B := by ring
  -- The difference of generator sums is bounded uniformly in the mask.
  have hsum := toda_row_lift_stopped_generator_sum_error m h C hh hC a g ha hg
  calc
    _ = |(v m - v τ) - (h * (∑ i ∈ Finset.range m, g i) -
          h * (∑ i ∈ Finset.range m, a i * g i))| := by congr 1; ring
    _ ≤ |v m - v τ| + |h * (∑ i ∈ Finset.range m, g i) -
          h * (∑ i ∈ Finset.range m, a i * g i)| := abs_sub _ _
    _ ≤ 2 * B + h * (m : ℝ) * C := add_le_add hvbound hsum

open Classical in
/-- On the literal witnesses of `exists_finite_start_toda_row_lift_stopped_mesh`,
the fixed-horizon path residual is integrable and has expectation zero. -/
theorem toda_row_lift_fixed_horizon_path_identity (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (T : ℝ≥0)
    (z : TodaState (n + 1) × TodaState n)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let U := TodaState (n + 1)
    let V := TodaState n
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let R := fun v : InputPaths n =>
      Real.exp (-(∫ r : ℝ in 0..(T : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
          (z.2 i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => z.2 i + v i T) / ψ z.2
    let M := ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R v))).prod W.toMeasure
    let X := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (⟨fun u => (F T z.1 (S T input.1) (scalarArc 0 T input.2) u,
          fun i => S T input.1 u i),
        (toda_row_lift_joint_path_continuous n T).comp
          ((continuous_const : Continuous (fun _ : Iic T => (z, input))).prodMk continuous_id)⟩ :
        C(Iic T, U × V))
    let Dx := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Dy := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun p : U × V =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (Dx j)) p (Dx j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Dy i)) p (Dy i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Dx i.castSucc)) p (Dy i)) +
      (∑ j, d p j * fderiv ℝ f p (Dx j)) +
      ∑ i, γ p.2 i * (fderiv ℝ f p (Dy i) + fderiv ℝ f p (Dx i.castSucc))
    (∀ input, Integrable (fun u => G (X input u)) (occupationTimeMeasure T)) ∧
    Integrable (fun input => f (X input ⟨T, le_rfl⟩) - f (X input ⟨0, (show (0 : ℝ≥0) ≤ T from zero_le)⟩) -
      ∫ u, G (X input u) ∂occupationTimeMeasure T) M ∧
    (∫ input, (f (X input ⟨T, le_rfl⟩) - f (X input ⟨0, (show (0 : ℝ≥0) ≤ T from zero_le)⟩) -
      ∫ u, G (X input u) ∂occupationTimeMeasure T) ∂M) = 0 := by
  classical
  intro ψ U V F S R M X Dx Dy b d γ G
  -- At zero time both observations coincide and the occupation measure vanishes.
  by_cases hT : T = 0
  · subst T
    simp only [OccupationExponential.occupationTimeMeasure_zero, integrable_zero_measure,
      integral_zero_measure, sub_self, integral_zero, implies_true]
    exact ⟨trivial, integrable_zero _ _ M, trivial⟩
  have hT : 0 < T := pos_of_ne_zero hT
  -- Retain the exact witnesses and the stopped estimate of the accepted provider.
  have hdata := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  obtain ⟨hs, hψ, htrans⟩ := hdata
  obtain ⟨_, K₀, _, _, hrest⟩ := htrans W hW
  dsimp only at hrest
  obtain ⟨L, _, _, _, P, hP, _, _, _, hterm, _, hgen⟩ := hrest
  have hmesh := hgen.2.2 f hf hfc
  have hGc : Continuous G :=
    toda_row_lift_generator_expression_continuous n ψ hs (fun y => (hψ y).2.1) f hf
  obtain ⟨B, C, hB, hC⟩ :=
    toda_row_lift_generator_expression_bounds n ψ hs (fun y => (hψ y).2.1) f hf hfc
  have hB₀ : 0 ≤ B := (norm_nonneg (f z)).trans (hB z)
  have hC₀ : 0 ≤ C := (norm_nonneg (G z)).trans (hC z)
  have hX : Continuous (fun q : (InputPaths n × C(ℝ≥0, ℝ)) × Iic T => X q.1 q.2) :=
    (toda_row_lift_joint_path_continuous n T).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hXt (u : Iic T) : Continuous (fun input => X input u) :=
    hX.comp (continuous_id.prodMk continuous_const)
  -- Pull mass one back from the accepted endpoint law to this full driver law.
  have hprob : IsProbabilityMeasure M := by
    have hp : IsProbabilityMeasure (M.map (fun input => X input ⟨T, le_rfl⟩)) := by
      have heq : M.map (fun input => X input ⟨T, le_rfl⟩) = P T z := (hterm T z).1
      rw [heq]
      infer_instance
    exact Measure.isProbabilityMeasure_of_map (hXt ⟨T, le_rfl⟩).measurable.aemeasurable
  let _ := hprob
  let time := fun (k j : ℕ) => (⟨((min j (k + 1) : ℕ) : ℝ≥0) * (T / ((k + 1 : ℕ) : ℝ≥0)),
    (toda_row_lift_stopped_mesh_grid T (k + 1) (Nat.succ_pos k)).1 _ (Nat.min_le_right _ _)⟩ : Iic T)
  let residual := fun k input => f (X input (time k (k + 1))) - f (X input (time k 0)) -
    ((T : ℝ) / (k + 1 : ℕ)) * ∑ i ∈ Finset.range (k + 1), G (X input (time k i))
  let limit := fun input => f (X input ⟨T, le_rfl⟩) - f (X input ⟨0, (show (0 : ℝ≥0) ≤ T from zero_le)⟩) -
    ∫ u, G (X input u) ∂occupationTimeMeasure T
  have htime (k : ℕ) : time k (k + 1) = ⟨T, le_rfl⟩ ∧ time k 0 = ⟨0, (show (0 : ℝ≥0) ≤ T from zero_le)⟩ := by
    constructor
    · apply Subtype.ext
      simpa only [time, Nat.min_self] using
        (toda_row_lift_stopped_mesh_grid T (k + 1) (Nat.succ_pos k)).2.2
    · apply Subtype.ext
      simp only [time, Nat.zero_min, Nat.cast_zero, zero_mul]
  -- Pathwise Riemann convergence is applied to the literal continuous path.
  have hpath (input : InputPaths n × C(ℝ≥0, ℝ)) :=
    toda_row_lift_path_uniform_sums T hT ⟨fun u => G (X input u), hGc.comp (X input).continuous⟩
  have hlimit (input) : Tendsto (fun k => residual k input) atTop (𝓝 (limit input)) := by
    have hsums : Tendsto (fun k : ℕ => ((T : ℝ) / (k + 1 : ℕ)) *
        ∑ i ∈ Finset.range (k + 1), G (X input (time k i))) atTop
        (𝓝 (∫ u, G (X input u) ∂occupationTimeMeasure T)) := by
      simpa only [time, Nat.cast_add, Nat.cast_one, ContinuousMap.coe_mk] using (hpath input).2
    simpa only [residual, limit, (htime _).1, (htime _).2] using
      (tendsto_const_nhds (x := f (X input ⟨T, le_rfl⟩) -
        f (X input ⟨0, (show (0 : ℝ≥0) ≤ T from zero_le)⟩))).sub hsums
  have hmeas (k : ℕ) : AEStronglyMeasurable (residual k) M := by
    apply Continuous.aestronglyMeasurable
    exact (((hf.continuous.comp (hXt _)).sub (hf.continuous.comp (hXt _))).sub
      (continuous_const.mul (continuous_finsetSum _ (fun i _ => hGc.comp (hXt _)))))
  -- The global test and generator bounds dominate every full residual.
  have hbound (k : ℕ) (input) : ‖residual k input‖ ≤ 2 * B + (T : ℝ) * C := by
    have hsum : ‖∑ i ∈ Finset.range (k + 1), G (X input (time k i))‖ ≤ (k + 1 : ℕ) * C := by
      calc
        _ ≤ ∑ i ∈ Finset.range (k + 1), ‖G (X input (time k i))‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range (k + 1), C := Finset.sum_le_sum (fun i _ => hC _)
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have heq : (T : ℝ) / (k + 1 : ℕ) * (k + 1 : ℕ) = T := div_mul_cancel₀ _ (by positivity)
    calc
      _ ≤ ‖f (X input (time k (k + 1))) - f (X input (time k 0))‖ +
          ‖((T : ℝ) / (k + 1 : ℕ)) * ∑ i ∈ Finset.range (k + 1), G (X input (time k i))‖ := norm_sub_le _ _
      _ ≤ (B + B) + ((T : ℝ) / (k + 1 : ℕ)) * ((k + 1 : ℕ) * C) := by
        apply add_le_add ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _)))
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [← mul_assoc, heq]; ring
  have hri (k) : Integrable (residual k) M :=
    Integrable.mono' (integrable_const (2 * B + (T : ℝ) * C)) (hmeas k)
      (ae_of_all M (hbound k))
  have hli : Integrable limit M :=
    Integrable.mono' (integrable_const (2 * B + (T : ℝ) * C))
      (aestronglyMeasurable_of_tendsto_ae _ hmeas (ae_of_all M hlimit))
      (ae_of_all M (fun input => le_of_tendsto' (hlimit input).norm (fun k => hbound k input)))
  have hint := tendsto_integral_of_dominated_convergence
    (fun _ => 2 * B + (T : ℝ) * C) hmeas (integrable_const _)
    (fun k => ae_of_all M (hbound k)) (ae_of_all M hlimit)
  refine ⟨fun input => (hpath input).1, hli, ?_⟩
  -- Compare full and stopped residuals on the measurable escape event.
  have hsmall (η : ℝ) (hη : 0 < η) :
      |∫ input, limit input ∂M| ≤ η + (2 * B + (T : ℝ) * C) * η := by
    obtain ⟨K, hK, hescape⟩ := toda_row_lift_compact_containment n ψ hψ W hW T
      {z} isCompact_singleton η hη
    let E := {input | ∃ u : Iic T, X input u ∉ K}
    have hE : MeasurableSet E := toda_row_lift_escape_measurable n T z K hK
    have hμE : M.real E < η := hescape z (mem_singleton z)
    have htpos : (0 : ℝ) < T := by exact_mod_cast hT
    obtain ⟨δ, hδ, hstop⟩ := hmesh K hK (η / T) (div_pos hη htpos)
    have hwidth : Tendsto (fun k : ℕ => (T : ℝ) / (k + 1 : ℕ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
    have hevent : ∀ᶠ k : ℕ in atTop,
        |∫ input, residual k input ∂M| ≤ η + (2 * B + (T : ℝ) * C) * η := by
      filter_upwards [hwidth.eventually (gt_mem_nhds hδ)] with k hk
      let m := k + 1
      let h : ℝ≥0 := T / m
      have hh : (h : ℝ) < δ := by exact hk
      let stateAt := fun input j => X input (time k j)
      let a := fun input i => if ∀ j ≤ i, stateAt input j ∈ K then (1 : ℝ) else 0
      let τ := fun input => Classical.choose
        (toda_row_lift_exists_first_exit m (fun j => stateAt input j ∈ K))
      let stopped := fun input => f (stateAt input (τ input)) - f (stateAt input 0) -
        (h : ℝ) * ∑ i ∈ Finset.range m, a input i * G (stateAt input i)
      have hsmesh := hstop z T hT m (Nat.succ_pos k) hh
      change Integrable (fun input => f (stateAt input (τ input)) - f (stateAt input 0)) M ∧
        Integrable (fun input => ∑ i ∈ Finset.range m, a input i * G (stateAt input i)) M ∧ _ at hsmesh
      have hsi : Integrable stopped M := hsmesh.1.sub (hsmesh.2.1.const_mul (h : ℝ))
      have hse : |∫ input, stopped input ∂M| ≤ η := by
        rw [integral_sub hsmesh.1 (hsmesh.2.1.const_mul (h : ℝ)), integral_const_mul]
        have heq : η / (T : ℝ) * (T : ℝ) = η := div_mul_cancel₀ η htpos.ne'
        exact heq ▸ hsmesh.2.2
      have htotal : (h : ℝ) * (m : ℝ) = T := by
        change (T : ℝ) / (m : ℝ) * (m : ℝ) = T
        exact div_mul_cancel₀ _ (by positivity)
      -- A path that never escapes has every mask equal to one and stop equal to m.
      have hoff : ∀ input ∉ E, residual k input = stopped input := by
        intro input hi
        have hall (j : ℕ) : stateAt input j ∈ K := by
          by_contra hj
          exact hi ⟨time k j, hj⟩
        have hτ : τ input = m := by
          obtain ⟨hle, _, hexit⟩ := Classical.choose_spec
            (toda_row_lift_exists_first_exit m (fun j => stateAt input j ∈ K))
          exact le_antisymm hle (Nat.le_of_not_gt (fun hlt => hexit hlt (hall _)))
        have ha (i : ℕ) : a input i = 1 := ite_eq_left (fun j _ => hall j)
        simp only [stopped, hτ, ha, one_mul]
        rfl
      have hon : ∀ input ∈ E, |residual k input - stopped input| ≤ 2 * B + (T : ℝ) * C := by
        -- On escape use the uniform error estimate, independently of the stop.
        intro input _
        have ha (i : ℕ) : a input i = 0 ∨ a input i = 1 := by
          dsimp only [a]
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
        have he := toda_row_lift_stopped_residual_error m (τ input) (h : ℝ) B C h.coe_nonneg hC₀
          (a input) (fun i => G (stateAt input i)) (fun i => f (stateAt input i)) ha
          (fun i => by simpa only [← Real.norm_eq_abs] using hC (stateAt input i))
          (fun i => by simpa only [← Real.norm_eq_abs] using hB (stateAt input i))
        rw [htotal] at he
        exact he
      have he := toda_row_lift_escape_expectation_bound M E hE (residual k) stopped
        (hri k) hsi (2 * B + (T : ℝ) * C) η hse hoff hon
      exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hμE.le
        (show 0 ≤ 2 * B + (T : ℝ) * C by positivity)) η)
    exact le_of_tendsto hint.abs hevent
  -- Let the containment tolerance tend to zero after taking the mesh limit.
  have hzero : |∫ input, limit input ∂M| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hden : 0 < 1 + (2 * B + (T : ℝ) * C) := by positivity
    have he := hsmall (ε / (1 + (2 * B + (T : ℝ) * C))) (div_pos hε hden)
    have heq : ε / (1 + (2 * B + (T : ℝ) * C)) +
        (2 * B + (T : ℝ) * C) * (ε / (1 + (2 * B + (T : ℝ) * C))) = ε := by
      field_simp
    rw [heq] at he
    simpa only [zero_add] using he
  exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))

open Classical in
/-- The fixed-horizon path has the intermediate transition law of the same
witness in `exists_finite_start_toda_row_lift_stopped_mesh`. -/
theorem toda_row_lift_fixed_horizon_marginal (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let U := TodaState (n + 1)
    let V := TodaState n
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let M := fun t (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t z.2 v))).prod W.toMeasure
    let X := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t z.2 a.1) (scalarArc 0 t a.2) u,
          fun i => S t z.2 a.1 u i),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, a))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    ∃ P : ℝ≥0 → Kernel (U × V) (U × V),
      (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
      (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
      ∀ (T : ℝ≥0) (z : U × V) (u : Iic T),
        (M T z).map (fun a => X T z a u) = P u.1 z := by
  classical
  intro ψ U V F S R M X
  -- Retain the transition and old-arc witnesses supplied by the stopped mesh.
  obtain ⟨_, _, htrans⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  obtain ⟨_, K, _, _, hrest⟩ := htrans W hW
  dsimp only at hrest
  obtain ⟨L, _, _, _, P, hP, hzero, hcomp, _, hterm, hpast, _⟩ := hrest
  refine ⟨P, hP, hzero, hcomp, ?_⟩
  intro T z ⟨s, hs⟩
  have hsle : s ≤ T := hs
  obtain ⟨q, rfl⟩ : ∃ q : ℝ≥0, T = s + q :=
    ⟨T - s, (add_tsub_cancel_of_le hsle).symm⟩
  -- Restrict the long lift through its old arcs and evaluate at the short endpoint.
  obtain ⟨_, _, _, _, hold, _, _⟩ := hpast s q z
  have hlaw := toda_row_lift_joint_path_prefix_of_old_arcs n s q z (M (s + q) z) (M s z) hold
  let pre : C(Iic s, Iic (s + q)) :=
    ⟨fun r => ⟨r.1, r.2.trans (show s ≤ s + q from le_self_add)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hx (t : ℝ≥0) : Measurable (X t z) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (toda_row_lift_joint_path_continuous n t).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hpre : Measurable (fun a => (X (s + q) z a).comp pre) :=
    (ContinuousMap.continuous_precomp pre).measurable.comp (hx (s + q))
  have heval : Measurable (fun p : C(Iic s, U × V) => p ⟨s, le_rfl⟩) :=
    ContinuousMap.measurable_eval _
  have hm := congrArg (fun μ => μ.map (fun p : C(Iic s, U × V) => p ⟨s, le_rfl⟩)) hlaw
  rw [Measure.map_map heval hpre, Measure.map_map heval (hx s)] at hm
  change (M (s + q) z).map (fun a => X (s + q) z a (pre ⟨s, le_rfl⟩)) =
    (M s z).map (fun a => X s z a ⟨s, le_rfl⟩) at hm
  have hend : (M s z).map (fun a => X s z a ⟨s, le_rfl⟩) = P s z := (hterm s z).1
  rw [hend] at hm
  exact hm

end PathLaws.Polymer.OCY
