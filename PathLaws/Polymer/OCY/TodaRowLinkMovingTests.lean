module

public import PathLaws.Polymer.OCY.TodaRowLinkForward
public import PathLaws.Polymer.OCY.TodaTimeDependentForward

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

/-- The generator in `exists_toda_row_link_two_forward_identities` preserves smoothness
of a smooth test when the lower Whittaker function is smooth and positive. -/
theorem toda_row_link_generator_smooth (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ ∞ f) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (z : U × V) (i : Fin (n + 1)) => Real.exp (z.1 i.succ - z.2 i)
    let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    ContDiff ℝ ∞ (fun z : U × V =>
      (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
      (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
      ∑ i : Fin (n + 1), γ z.2 i *
        (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))) := by
  classical
  intro U V X Y b d γ
  -- Directional differentiation preserves smoothness, including mixed directions.
  have hfirst (v : U × V) : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hsecond (v w : U × V) : ContDiff ℝ ∞
      (fun z => fderiv ℝ (fun p => fderiv ℝ f p v) z w) :=
    ((hfirst v).fderiv_right (by simp)).clm_apply contDiff_const
  -- The lower logarithmic derivative is smooth because its denominator is positive.
  have hgamma (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun z : U × V => γ z.2 i) := by
    have hn : ContDiff ℝ ∞ (fun y : V => fderiv ℝ ψ y (Pi.single i 1)) :=
      (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    exact (hn.comp contDiff_snd).div (hψ.comp contDiff_snd) (fun z => (hpos z.2).ne')
  -- The exponential drift coefficients are smooth in each coordinate.
  have hb (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun z : U × V => b z i) := by
    exact (((contDiff_apply ℝ ℝ i.succ).comp contDiff_fst).sub
      ((contDiff_apply ℝ ℝ i).comp contDiff_snd)).exp
  have hd (j : Fin (n + 2)) : ContDiff ℝ ∞ (fun z : U × V => d z j) := by
    change ContDiff ℝ ∞ (fun z : U × V => (Fin.snoc (b z) 0 : U) j - (Fin.cons 0 (b z) : U) j)
    apply ContDiff.sub
    · cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using (contDiff_const : ContDiff ℝ ∞ (fun _ : U × V => (0 : ℝ)))
      | cast i => simpa only [Fin.snoc_castSucc] using hb i
    · cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (contDiff_const : ContDiff ℝ ∞ (fun _ : U × V => (0 : ℝ)))
      | succ i => simpa only [Fin.cons_succ] using hb i
  -- Assemble the covariance, mixed, and drift sums.
  exact (((contDiff_const.mul ((ContDiff.sum fun j _ => hsecond (X j) (X j)).add
    (ContDiff.sum fun i _ => hsecond (Y i) (Y i)))).add
    (ContDiff.sum fun i _ => hsecond (X i.castSucc) (Y i))).add
    (ContDiff.sum fun j _ => (hd j).mul (hfirst (X j)))).add
    (ContDiff.sum fun i _ => (hgamma i).mul
      ((hfirst (Y i)).add (hfirst (X i.castSucc))))

/-- Joint directional derivatives of a smooth time-state test are smooth; the
spatial direction has zero time component, as in `toda_time_dependent_forward`. -/
theorem toda_moving_test_spatial_derivative_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℝ × E → ℝ) (hF : ContDiff ℝ ∞ F) (v : E) :
    ContDiff ℝ ∞ (fun p : ℝ × E =>
      fderiv ℝ (fun z => F (p.1, z)) p.2 v) := by
  -- Restrict the full derivative along the affine fixed-time inclusion.
  have heq (p : ℝ × E) : fderiv ℝ (fun z => F (p.1, z)) p.2 v =
      fderiv ℝ F p (0, v) := by
    have hi : HasFDerivAt (fun z : E => (p.1, z))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have h := ((hF.differentiable (by simp) p).hasFDerivAt.comp p.2 hi).fderiv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, Function.comp_def, ContinuousLinearMap.id_apply] using congrArg (fun L : E →L[ℝ] ℝ => L v) h
  -- A full derivative applied to a constant direction remains jointly smooth.
  simpa only [heq] using (hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × E => ((0 : ℝ), v)))


/-- The full mixed generator from `exists_toda_row_link_two_forward_identities`
is jointly smooth on time and state when its moving test is jointly smooth. -/
theorem toda_moving_test_generator_smooth (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (F : ℝ × (TodaState (n + 1) × TodaState n) → ℝ) (hF : ContDiff ℝ ∞ F) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (z : U × V) (i : Fin (n + 1)) => Real.exp (z.1 i.succ - z.2 i)
    let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    ContDiff ℝ ∞ (fun p : ℝ × (U × V) =>
      (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun z => fderiv ℝ (fun q => F (p.1, q)) z (X j)) p.2 (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ
          (fun z => fderiv ℝ (fun q => F (p.1, q)) z (Y i)) p.2 (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ
        (fun z => fderiv ℝ (fun q => F (p.1, q)) z (X i.castSucc)) p.2 (Y i)) +
      (∑ j : Fin (n + 2), d p.2 j * fderiv ℝ (fun q => F (p.1, q)) p.2 (X j)) +
      ∑ i : Fin (n + 1), γ p.2.2 i *
        (fderiv ℝ (fun q => F (p.1, q)) p.2 (Y i) +
          fderiv ℝ (fun q => F (p.1, q)) p.2 (X i.castSucc))) := by
  classical
  intro U V X Y b d γ
  -- Apply the affine inclusion twice to obtain all mixed spatial derivatives.
  have hfirst (v : U × V) : ContDiff ℝ ∞ (fun p : ℝ × (U × V) =>
      fderiv ℝ (fun z => F (p.1, z)) p.2 v) :=
    toda_moving_test_spatial_derivative_smooth F hF v
  have hsecond (v w : U × V) : ContDiff ℝ ∞ (fun p : ℝ × (U × V) =>
      fderiv ℝ (fun z => fderiv ℝ (fun q => F (p.1, q)) z v) p.2 w) :=
    toda_moving_test_spatial_derivative_smooth _ (hfirst v) w
  -- Pull the smooth Whittaker and exponential coefficients back from state space.
  have hgamma (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun p : ℝ × (U × V) => γ p.2.2 i) := by
    have hn : ContDiff ℝ ∞ (fun y : V => fderiv ℝ ψ y (Pi.single i 1)) :=
      (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    exact (hn.comp (contDiff_snd.comp contDiff_snd)).div
      (hψ.comp (contDiff_snd.comp contDiff_snd)) (fun p => (hpos p.2.2).ne')
  have hb (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun z : U × V => b z i) := by
    exact (((contDiff_apply ℝ ℝ i.succ).comp contDiff_fst).sub
      ((contDiff_apply ℝ ℝ i).comp contDiff_snd)).exp
  have hd (j : Fin (n + 2)) : ContDiff ℝ ∞ (fun z : U × V => d z j) := by
    change ContDiff ℝ ∞ (fun z : U × V => (Fin.snoc (b z) 0 : U) j - (Fin.cons 0 (b z) : U) j)
    apply ContDiff.sub
    · cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using (contDiff_const : ContDiff ℝ ∞ (fun _ : U × V => (0 : ℝ)))
      | cast i => simpa only [Fin.snoc_castSucc] using hb i
    · cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (contDiff_const : ContDiff ℝ ∞ (fun _ : U × V => (0 : ℝ)))
      | succ i => simpa only [Fin.cons_succ] using hb i
  -- Assemble the covariance, mixed, and drift sums.
  exact (((contDiff_const.mul ((ContDiff.sum fun j _ => hsecond (X j) (X j)).add
    (ContDiff.sum fun i _ => hsecond (Y i) (Y i)))).add
    (ContDiff.sum fun i _ => hsecond (X i.castSucc) (Y i))).add
    (ContDiff.sum fun j _ => ((hd j).comp contDiff_snd).mul (hfirst (X j)))).add
    (ContDiff.sum fun i _ => (hgamma i).mul
      ((hfirst (Y i)).add (hfirst (X i.castSucc))))


/-- The actual time derivative of the moving test used by
`toda_time_dependent_forward_of_occupation` is smooth, compactly supported in
the common spatial set, and differentiates each time section. -/
theorem toda_moving_test_time_derivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℝ × E → ℝ) (hF : ContDiff ℝ ∞ F)
    (K : Set E) (hK : IsCompact K) (hz : ∀ t z, z ∉ K → F (t, z) = 0) :
    let D := fun t z => fderiv ℝ F (t, z) (1, 0)
    ContDiff ℝ ∞ (fun p : ℝ × E => D p.1 p.2) ∧
    (∀ t, ContDiff ℝ ∞ (D t) ∧ HasCompactSupport (D t)) ∧
    (∀ t z, z ∉ K → D t z = 0) ∧
    (∀ t z, HasDerivAt (fun s => F (s, z)) (D t z) t) := by
  intro D
  -- Evaluate the full derivative in the unit-time direction.
  have hD : ContDiff ℝ ∞ (fun p : ℝ × E => D p.1 p.2) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hd (t : ℝ) (z : E) : HasDerivAt (fun s => F (s, z)) (D t z) t := by
    have hi : HasDerivAt (fun s : ℝ => (s, z)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact ((hF.differentiable (by simp) (t, z)).hasFDerivAt.comp_hasDerivAt t hi)
  -- Outside the common support, every time section is identically zero.
  have hzero (t : ℝ) (z : E) (hzk : z ∉ K) : D t z = 0 := by
    have heq : (fun s : ℝ => F (s, z)) = fun _ => 0 := funext (fun s => hz s z hzk)
    have ht := hd t z
    rw [heq] at ht
    exact ht.unique (hasDerivAt_const t 0)
  refine ⟨hD, ?_, hzero, hd⟩
  intro t
  -- Restriction to a fixed time is smooth and retains the same compact support.
  exact ⟨hD.comp (contDiff_const.prodMk contDiff_id),
    HasCompactSupport.intro hK (fun z hzk => hzero t z hzk)⟩


/-- The generator from `exists_toda_row_link_two_forward_identities` vanishes
outside any closed set containing the test support, including its mixed terms. -/
theorem toda_row_link_generator_zero_outside (n : ℕ)
    (ψ : TodaState n → ℝ) (f : TodaState (n + 1) × TodaState n → ℝ)
    (K : Set (TodaState (n + 1) × TodaState n)) (hK : IsClosed K)
    (hf : ∀ z, z ∉ K → f z = 0) (z : TodaState (n + 1) × TodaState n) (hz : z ∉ K) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
      fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
      ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
    (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
    (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
    ∑ i : Fin (n + 1), γ z.2 i * (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)) = 0 := by
  classical
  intro U V X Y b d γ
  -- The closed set contains the topological support of the test.
  have hs : tsupport f ⊆ K := closure_minimal (fun p hp => by
    by_contra hpk
    exact hp (hf p hpk)) hK
  have hnot : z ∉ tsupport f := fun h => hz (hs h)
  -- First and second directional derivatives vanish outside that support.
  have hfirst (v : U × V) : fderiv ℝ f z v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hnot]
    rfl
  have hsecond (v w : U × V) : fderiv ℝ (fun p => fderiv ℝ f p v) z w = 0 := by
    have hn : z ∉ tsupport (fun p => fderiv ℝ f p v) :=
      fun h => hnot ((tsupport_fderiv_apply_subset ℝ v) h)
    rw [fderiv_of_notMem_tsupport ℝ hn]
    rfl
  -- Every covariance and drift summand has a vanishing derivative factor.
  simp only [hfirst, hsecond, Finset.sum_const_zero, add_zero, mul_zero]


/-- The actual Toda generator admits moving tests under the static occupation
identity in `toda_time_dependent_forward_of_occupation`. -/
theorem toda_row_link_moving_forward_adapter (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (μ : ℝ≥0 → Measure (TodaState (n + 1) × TodaState n))
    (hp : ∀ t, IsProbabilityMeasure (μ t)) (T : ℝ≥0)
    (F : ℝ × (TodaState (n + 1) × TodaState n) → ℝ) (hF : ContDiff ℝ ∞ F)
    (K : Set (TodaState (n + 1) × TodaState n)) (hK : IsCompact K)
    (hz : ∀ t z, z ∉ K → F (t, z) = 0) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (f : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ f p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))
    let D := fun t z => fderiv ℝ F (t, z) (1, 0)
    (∀ f : U × V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ q ≤ T,
      Integrable f (μ q) ∧ Integrable f (μ 0) ∧
      (∀ u : Iic q, Integrable (G f) (μ u.1)) ∧
      Integrable (fun u : Iic q => ∫ z, G f z ∂μ u.1) (occupationTimeMeasure q) ∧
      (∫ z, f z ∂μ q) - (∫ z, f z ∂μ 0) =
        ∫ u : Iic q, ∫ z, G f z ∂μ u.1 ∂occupationTimeMeasure q) →
    Integrable (fun z => F (T, z)) (μ T) ∧ Integrable (fun z => F (0, z)) (μ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z => D t z + G (fun y => F (t, y)) z)
      (μ t.toNNReal)) ∧
    IntervalIntegrable (fun s : ℝ => ∫ z, (D s z + G (fun y => F (s, y)) z)
      ∂μ s.toNNReal) volume 0 T ∧
    (∫ z, F (T, z) ∂μ T) - (∫ z, F (0, z) ∂μ 0) =
      ∫ s : ℝ in 0..T, ∫ z, (D s z + G (fun y => F (s, y)) z) ∂μ s.toNNReal := by
  classical
  intro U V X Y b d γ G D hstatic
  let C : Set (U × V → ℝ) := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  let H := fun t z => F (t, z)
  -- Certify the time derivative and compact smooth spatial slices.
  obtain ⟨hD, hDslice, hDzero, hd⟩ := toda_moving_test_time_derivative F hF K hK hz
  have hslice (t : ℝ) : ContDiff ℝ ∞ (H t) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hsliceK (t : ℝ) : HasCompactSupport (H t) :=
    HasCompactSupport.intro hK (fun z hzk => hz t z hzk)
  have hGzero (t : ℝ) (z : U × V) (hzk : z ∉ K) : G (H t) z = 0 :=
    toda_row_link_generator_zero_outside n ψ (H t) K hK.isClosed (hz t) z hzk
  have htest (t : ℝ) : H t ∈ C ∧ D t ∈ C ∧ G (H t) ∈ C := by
    refine ⟨⟨hslice t, hsliceK t⟩, hDslice t, ?_⟩
    exact ⟨toda_row_link_generator_smooth n ψ hψ hpos (H t) (hslice t),
      HasCompactSupport.intro hK (hGzero t)⟩
  have hG := toda_moving_test_generator_smooth n ψ hψ hpos F hF
  -- Apply the general occupation identity with the established test certificates.
  refine ⟨(hstatic (H T) (hslice T) (hsliceK T) T le_rfl).1,
    (hstatic (H 0) (hslice 0) (hsliceK 0) 0 (zero_le : (0 : ℝ≥0) ≤ T)).1, ?_⟩
  exact toda_time_dependent_forward_of_occupation μ hp C (fun _ hf => hf) G T
    (fun f hf q hq => hstatic f hf.1 hf.2 q hq) K hK H D
    (fun t _ => htest t) hF.continuous.continuousOn hD.continuous.continuousOn
    hG.continuous.continuousOn (fun t _ z hzk => ⟨hz t z hzk, hDzero t z hzk, hGzero t z hzk⟩)
    (fun t _ z => hd t z)


open Classical in
/-- Moving-test forward identities for the common witnesses and generator of
`exists_toda_row_link_two_forward_identities`. -/
theorem exists_toda_row_link_two_moving_forward_identities (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψL := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψL y (Pi.single i 1) / ψL y
    let G := fun (f : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ f p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))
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
        ψL (fun i => y i + v i t) / ψL y
    let M := fun t (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t z.2 v))).prod W.toMeasure
    let J := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t z.2 a.1) (RowLiftAux.scalarArc 0 t a.2) u,
          fun i => S t z.2 a.1 u i),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, a))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    ∃ ψU : U → ℝ, ContDiff ℝ ∞ ψU ∧ (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      ContDiff ℝ ∞ ψL ∧ (∀ y, whittaker_value n y (ψL y)) ∧
      ∃ K : ℝ≥0 → Kernel U U, is_conservative_transition_semigroup (n + 1) K ∧
        (∀ (t : ℝ≥0) (x : U), K t x =
      Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
        ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψL y / ψU x))).map
            (fun y => (x, y))) ∧
      (∀ x, (Λ x).map Prod.fst = Measure.dirac x) ∧
      (∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ ∞ (fun z => ∫ p, f p ∂Λ z) ∧
        HasCompactSupport (fun z => ∫ p, f p ∂Λ z) ∧ ∀ z,
          Integrable f (Λ z) ∧ Integrable (G f) (Λ z) ∧
          toda_generator_value (n + 1) ψU (fun z => ∫ p, f p ∂Λ z) z
            (∫ p, G f p ∂Λ z)) ∧
      (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
      (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
      (∀ (T : ℝ≥0) (z : U × V) (u : Iic T),
        (M T z).map (fun a => J T z a u) = P u.1 z) ∧
      (∀ x, (Kernel.comp (P 0) Λ) x = Λ x ∧ (Kernel.comp Λ (K 0)) x = Λ x) ∧
      (∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ (T : ℝ≥0) (x : U),
          Integrable f ((Kernel.comp (P T) Λ) x) ∧ Integrable f (Λ x) ∧
          (∀ u : Iic T, Integrable (G f) ((Kernel.comp (P u.1) Λ) x)) ∧
          Integrable (fun u : Iic T => ∫ y, G f y ∂(Kernel.comp (P u.1) Λ) x)
            (occupationTimeMeasure T) ∧
          (∫ y, f y ∂(Kernel.comp (P T) Λ) x) - (∫ y, f y ∂Λ x) =
            ∫ u : Iic T, ∫ y, G f y ∂(Kernel.comp (P u.1) Λ) x ∂occupationTimeMeasure T) ∧
      (∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ (T : ℝ≥0) (x : U),
          Integrable f ((Kernel.comp Λ (K T)) x) ∧ Integrable f (Λ x) ∧
          (∀ u : Iic T, Integrable (G f) ((Kernel.comp Λ (K u.1)) x)) ∧
          Integrable (fun u : Iic T => ∫ y, G f y ∂(Kernel.comp Λ (K u.1)) x)
            (occupationTimeMeasure T) ∧
          (∫ y, f y ∂(Kernel.comp Λ (K T)) x) - (∫ y, f y ∂Λ x) =
            ∫ u : Iic T, ∫ y, G f y ∂(Kernel.comp Λ (K u.1)) x ∂occupationTimeMeasure T) ∧
      (∀ (H : ℝ × (U × V) → ℝ), ContDiff ℝ ∞ H →
        ∀ (B : Set (U × V)), IsCompact B → (∀ t z, z ∉ B → H (t, z) = 0) →
        ∀ (T : ℝ≥0) (x : U),
          let D := fun t z => fderiv ℝ H (t, z) (1, 0)
          let Q := fun (μ : ℝ≥0 → Measure (U × V)) =>
            Integrable (fun z => H (T, z)) (μ T) ∧ Integrable (fun z => H (0, z)) (μ 0) ∧
            (∀ t ∈ Icc (0 : ℝ) T, Integrable
              (fun z => D t z + G (fun y => H (t, y)) z) (μ t.toNNReal)) ∧
            IntervalIntegrable (fun s : ℝ => ∫ z,
              (D s z + G (fun y => H (s, y)) z) ∂μ s.toNNReal) volume 0 T ∧
            (∫ z, H (T, z) ∂μ T) - (∫ z, H (0, z) ∂μ 0) =
              ∫ s : ℝ in 0..T, ∫ z,
                (D s z + G (fun y => H (s, y)) z) ∂μ s.toNNReal
          Q (fun t => (Kernel.comp (P t) Λ) x) ∧
          Q (fun t => (Kernel.comp Λ (K t)) x)) := by
  classical
  intro ψL P U V X Y b d γ G F S R M J
  -- Retain all static data and both identities from the same choice of witnesses.
  obtain ⟨ψU, hs, hψU, hψL, hval, K, hsem, hK, Λ, hΛ, hfiber, hfst,
    hlink, hP, hPzero, hPcomp, hmarg, hzero, hfirst, hsecond⟩ :=
    exists_toda_row_link_two_forward_identities n W hW
  refine ⟨ψU, hs, hψU, hψL, hval, K, hsem, hK, Λ, hΛ, hfiber, hfst,
    hlink, hP, hPzero, hPcomp, hmarg, hzero, hfirst, hsecond, ?_⟩
  intro H hH B hB hz T x D Q
  let := hΛ
  -- Each composition is a probability law and starts at the same link.
  have hp1 (t : ℝ≥0) : IsProbabilityMeasure ((Kernel.comp (P t) Λ) x) := by
    let := hP t
    infer_instance
  have hp2 (t : ℝ≥0) : IsProbabilityMeasure ((Kernel.comp Λ (K t)) x) := by
    let := hsem.1 t
    infer_instance
  constructor
  · apply toda_row_link_moving_forward_adapter n ψL hψL (fun y => (hval y).2.1)
      (fun t => (Kernel.comp (P t) Λ) x) hp1 T H hH B hB hz
    intro f hf hfc q _
    rw [(hzero x).1]
    exact hfirst f hf hfc q x
  · apply toda_row_link_moving_forward_adapter n ψL hψL (fun y => (hval y).2.1)
      (fun t => (Kernel.comp Λ (K t)) x) hp2 T H hH B hB hz
    intro f hf hfc q _
    rw [(hzero x).2]
    exact hsecond f hf hfc q x

end PathLaws.Polymer.OCY
